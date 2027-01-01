import ProofLab.Abelian.Templates
import ProofLab.Abelian.Chain

/-! Independent choices at interior positions and decoding by fixed block lengths. -/
namespace ProofLab.Abelian

def countRow (l r : Word) {k : ℕ} (x : CountInput k) : Row := fun i =>
  let block := if i = 0 then l else if i+1 = k then r else
    if h : i-1 < k-2 then inner109 (x.1 ⟨i-1,h⟩) else []
  rotateWord block (x.2.val[i]?.getD 0)

variable (l r : Word) {k : ℕ} (x : CountInput k)

theorem countRow_first (hk : 3 ≤ k) : countRow l r x 0 =
    rotateWord l (x.2.val[0]'(by have := x.2.property.1; omega)) := by
  have h : 0 < x.2.val.length := by have := x.2.property.1; omega
  simp [countRow, List.getElem?_eq_getElem h]

theorem countRow_inner (hk : 3 ≤ k) {i : ℕ} (lo : 0 < i) (hi : i + 1 < k) :
    countRow l r x i = rotateWord (inner109 (x.1 ⟨i-1,by omega⟩))
      (x.2.val[i]'(by have := x.2.property.1; omega)) := by
  have h : i < x.2.val.length := by have := x.2.property.1; omega
  simp [countRow, ne_of_gt lo, ne_of_lt hi, show i-1 < k-2 by omega, List.getElem?_eq_getElem h]

theorem countRow_last (hk : 3 ≤ k) {i : ℕ} (hi : i + 1 = k) : countRow l r x i =
    rotateWord r (x.2.val[i]'(by have := x.2.property.1; omega)) := by
  have h : i < x.2.val.length := by have := x.2.property.1; omega
  simp [countRow, show i ≠ 0 by omega, hi, List.getElem?_eq_getElem h]

private theorem countRow_length (hk : 3 ≤ k) {i : ℕ} (hi : i < k) :
    (countRow l r x i).length = if i = 0 then l.length else if i+1 = k then r.length else 109 := by
  by_cases a : i = 0
  · subst i; simp [countRow_first l r x hk]
  by_cases b : i+1 = k
  · simp [countRow_last l r x hk b, a, b]
  rw [countRow_inner l r x hk (by omega) (by omega), length_rotateWord,
    length_K109 (inner109_mem _), ite_eq_right a, ite_eq_right b]

theorem length_countRow (hk : 3 ≤ k) :
    (build (countRow l r x) k).length = l.length + r.length + 109*(k-2) := by
  have h (j : ℕ) (hj : j+1 < k) :
      pos (countRow l r x) (j+1) = l.length + 109*j := by
    induction j with
    | zero => simp [pos_step, countRow_length l r x hk (by omega : 0 < k)]
    | succ j ih =>
      rw [pos_step, ih (by omega), countRow_length l r x hk (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), Nat.mul_succ]
      omega
  change pos (countRow l r x) k = _
  have e := pos_step (countRow l r x) (k-1)
  rw [show k-1+1 = k by omega, countRow_length l r x hk (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega)] at e
  have v := h (k-2) (by omega)
  rw [show k-2+1 = k-1 by omega] at v
  omega

theorem ends_countRow (hk : 3 ≤ k) :
    ∃ a b v, build (countRow l r x) k = rotateWord l a ++ v ++ rotateWord r b := by
  let f := countRow l r x
  obtain ⟨v,hv⟩ := build_suffix f (by omega : 1 ≤ k-1)
  have e : build f k = build f (k-1) ++ f (k-1) := by
    rw [← build, show (k-1).succ = k by omega]
  rw [hv, build, build, List.nil_append] at e
  unfold f at e
  rw [countRow_first l r x hk, countRow_last l r x hk (by omega)] at e
  exact ⟨_,_,v,e⟩

private theorem read_build {f g : Row} {n : ℕ}
    (len : ∀ i < n, (f i).length = (g i).length)
    (eq : build f n = build g n) (i : ℕ) (hi : i < n) : f i = g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [build, build] at eq
    have h := len n (by omega)
    by_cases e : i = n
    · subst i
      exact List.append_inj_right' eq h
    · exact ih (fun j hj => len j (by omega)) (List.append_inj_left' eq h) (by omega)

private theorem read_rotated {w : Word} (all : ∀ c : Letter, c ∈ w) {a b : Letter}
    (eq : rotateWord w a = rotateWord w b) : a = b :=
  add_left_cancel (List.map_inj_left.mp eq 0 (all 0))

theorem countRow_injective {l r : Word} (sep : SeparateEnds l r) (hk : 3 ≤ k) :
    Function.Injective (fun x : CountInput k => build (countRow l r x) k) := by
  intro x y eq
  have h (i : ℕ) (hi : i < k) : countRow l r x i = countRow l r y i :=
    read_build (fun j hj => (countRow_length l r x hk hj).trans
      (countRow_length l r y hk hj).symm) eq i hi
  apply Prod.ext
  · funext j
    have u := h (j.val+1) (by omega)
    rw [countRow_inner l r x hk (by omega) (by omega),
        countRow_inner l r y hk (by omega) (by omega)] at u
    exact (inner109_injective u).1
  · apply Subtype.ext
    apply List.ext_getElem (x.2.property.1.trans y.2.property.1.symm)
    intro i hi _
    have u := h i (by have := x.2.property.1; omega)
    by_cases a : i = 0
    · subst i
      rw [countRow_first l r x hk, countRow_first l r y hk] at u
      exact read_rotated sep.leftAll u
    by_cases b : i+1 = k
    · rw [countRow_last l r x hk b, countRow_last l r y hk b] at u
      exact read_rotated sep.rightAll u
    have e : i+1 < k := by have := x.2.property.1; omega
    rw [countRow_inner l r x hk (by omega) e, countRow_inner l r y hk (by omega) e] at u
    exact (inner109_injective u).2

theorem count_of_rows
    (h : ∀ k ≥ 3, ∀ l ∈ L109, ∀ r ∈ R109, ∀ x : CountInput k,
      Short (build (countRow l r x) k) 40)
    (n : ℕ) (hn : 219 ≤ n) :
    let k := (n + 108) / 109
    12 ^ (k - 1) * number Avoids k ≤ number (fun w => Short w 40) n := by
  let k := (n + 108) / 109
  have hk : 3 ≤ k := by unfold k; omega
  obtain ⟨l,hl,r,hr,e⟩ := sum109 (n := n-109*(k-2)) (by unfold k; omega) (by unfold k; omega)
  have sep := separate109 hl hr
  exact count_of_injection sep (by omega : 2 ≤ k) (countRow_injective sep hk)
    (fun x => ends_countRow l r x hk)
    (fun x => by rw [length_countRow l r x hk, e]; unfold k; omega)
    (h k hk l hl r hr)

end ProofLab.Abelian
