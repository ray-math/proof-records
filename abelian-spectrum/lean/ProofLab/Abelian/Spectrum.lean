import ProofLab.Abelian.CountRow
import ProofLab.Abelian.Minimum

/-! Lengths for the fixed and variable 85-letter constructions and the counting consequences. -/
namespace ProofLab.Abelian

def row (w l m r : Word) : Row := fun i =>
  rotateWord (if i = 0 then l else if i + 1 = w.length then r else m) (w[i]?.getD 0)

theorem row_at (w l m r : Word) {i : ℕ} (hi : i < w.length) :
    row w l m r i = rotateWord (if i = 0 then l else if i + 1 = w.length then r else m) w[i] := by
  simp [row, List.getElem?_eq_getElem hi]

theorem length_row (w l m r : Word) (hw : 2 ≤ w.length) :
    (build (row w l m r) w.length).length = l.length + r.length + m.length * (w.length - 2) := by
  let f := row w l m r
  have h (j : ℕ) (hj : j + 1 < w.length) :
      pos f (j + 1) = l.length + m.length * j := by
    induction j with
    | zero => simp [pos_step, f, row]
    | succ j ih =>
      have hl : (f (j+1)).length = m.length := by
        simp [f, row, show j + 1 + 1 ≠ w.length by omega]
      rw [pos_step, ih (by omega), hl, Nat.mul_succ, Nat.add_assoc]
  change pos f w.length = _
  have e := pos_step f (w.length-1)
  have hr : (f (w.length-1)).length = r.length := by
    simp [f, row, show w.length - 1 ≠ 0 by omega, show w.length - 1 + 1 = w.length by omega]
  rw [show w.length-1+1 = w.length by omega, hr] at e
  have v := h (w.length-2) (by omega)
  rw [show w.length-2+1 = w.length-1 by omega] at v
  rw [e,v,Nat.add_right_comm]

def Uniform85 : Prop :=
  ∀ w : Word, Avoids w → 2 ≤ w.length → Short (build (row w KL K KR) w.length) 14

def Variable85 : Prop :=
  ∀ w : Word, Avoids w → 3 ≤ w.length → ∀ l ∈ L85, ∀ r ∈ R85,
    Short (build (row w l K r) w.length) 30

def Variable109 : Prop :=
  ∀ k ≥ 3, ∀ l ∈ L109, ∀ r ∈ R109, ∀ x : CountInput k, Short (build (countRow l r x) k) 40

theorem uniform_of_rows (h : Uniform85) (w : Word) (ha : Avoids w) (hw : 2 ≤ w.length) :
    ∃ v : Word, v.length = 85 * w.length ∧ Short v 14 := by
  refine ⟨_, ?_, h w ha hw⟩
  rw [length_row _ _ _ _ hw, length_K, length_KL, length_KR]
  omega

private theorem avoids_two : Avoids [0,1] := by
  intro i j bad
  obtain ⟨hj,b,e⟩ := (atSquare_iff _ _ _).mp bad
  simp at b
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 1 := by omega
  exact (by decide : ([(0 : Letter)] : Word).count 0 ≠ ([1] : Word).count 0) (e 0)

theorem unbounded_short_of_rows (h : Uniform85) (n : ℕ) :
    ∃ w : Word, n ≤ w.length ∧ Short w 14 := by
  suffices ∃ w : Word, n + 2 ≤ w.length ∧ Short w 14 by
    obtain ⟨w,hn,hw⟩ := this
    exact ⟨w, by omega, hw⟩
  induction n with
  | zero =>
    obtain ⟨w,e,hw⟩ := uniform_of_rows h _ avoids_two (by decide)
    exact ⟨w, by rw [e]; decide, hw⟩
  | succ n ih =>
    obtain ⟨w,hn,hw⟩ := ih
    obtain ⟨v,e,hv⟩ := uniform_of_rows h w hw.1 (by omega)
    exact ⟨v, by omega, hv⟩

theorem unbounded_of_rows (h : Uniform85) (n : ℕ) :
    ∃ w : Word, n ≤ w.length ∧ Extremal w := by
  obtain ⟨w,hn,hw⟩ := unbounded_short_of_rows h n
  exact ⟨w,hn,hw.extremal⟩

theorem avoids_of_rows (h : Uniform85) (k : ℕ) :
    ∃ w : Word, w.length = k ∧ Avoids w := by
  obtain ⟨v,hv,ha⟩ := unbounded_short_of_rows h k
  exact ⟨v.take k, by simp [hv], avoids_take ha.1 k⟩

theorem short30_of_rows (u : Uniform85) (v : Variable85) (n : ℕ) (hn : 171 ≤ n) :
    ∃ w : Word, w.length = n ∧ Short w 30 := by
  let k := (n+84)/85
  obtain ⟨w,hw,ha⟩ := avoids_of_rows u k
  have h3 : 3 ≤ w.length := by unfold k at hw; omega
  obtain ⟨l,hl,r,hr,e⟩ := sum85 (n := n-85*(w.length-2))
    (by unfold k at hw; omega) (by unfold k at hw; omega)
  refine ⟨_,?_,v w ha h3 l hl r hr⟩
  rw [length_row _ _ _ _ (by omega), length_K, e]
  unfold k at hw
  omega

variable (u : Uniform85) (v : Variable85) (small : ∀ n, 12 ≤ n → n ≤ 170 → Spectrum n)
include u v small

theorem spectrum_of_rows (n : ℕ) (hn : 12 ≤ n) : Spectrum n := by
  by_cases hi : n ≤ 170
  · exact small n hn hi
  obtain ⟨w,hw,hs⟩ := short30_of_rows u v n (by omega)
  exact ⟨w,hw,hs.extremal⟩

theorem spectrum_iff_of_rows (n : ℕ) : Spectrum n ↔ 12 ≤ n :=
  ⟨Spectrum.length_ge, spectrum_of_rows u v small n⟩

theorem growth_of_rows (c : Variable109) (n : ℕ) (hn : 12 ≤ n) : Growth n :=
  growth_of_count (spectrum_of_rows u v small) (count_of_rows c) n hn

theorem shortGrowth_of_rows (c : Variable109) (n : ℕ) (hn : 219 ≤ n) : ShortGrowth n :=
  shortGrowth_of_count (spectrum_of_rows u v small) (count_of_rows c) n hn

end ProofLab.Abelian
