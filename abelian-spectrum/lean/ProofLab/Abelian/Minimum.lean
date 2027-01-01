import ProofLab.Abelian.Counting

import ProofLab.Abelian.CertificateWeight

/-!
For the lower bound it suffices to test both ends and one interior insertion.
The search grows a suffix to the left. Each new symbol can be restricted to
the ones already used and the next unused symbol, by a transposition fixing
the old suffix. A square at the front excludes every further extension.
-/

namespace ProofLab.Abelian
namespace Minimum
open Certificate

def equalCounts (u v : Word) : Bool :=
  u.count 0 == v.count 0 && u.count 1 == v.count 1 &&
  u.count 2 == v.count 2 && u.count 3 == v.count 3

def first (w : Word) (h : ℕ) : Bool :=
  if h.blt 256 then weight w + weight (w.drop (h+h)) == 2 * weight (w.drop h)
  else equalCounts (w.take h) ((w.drop h).take h)

def starts (w : Word) : ℕ → Bool
  | 0 => false
  | h+1 => starts w h || first w (h+1)

def square (w : Word) : Bool := starts w (w.length / 2)

def clear : Word → Bool
  | [] => true
  | a :: w => !square (a :: w) && clear w

def escape (w : Word) : Bool :=
  !square (3 :: w) || !square (2 :: w) || !square (1 :: w) || !square (0 :: w) ||
  clear (w ++ [0]) || clear (w ++ [1]) || clear (w ++ [2]) || clear (w ++ [3]) ||
  clear (put w 4 (w.headD 0))

def branches (k : ℕ) (f : Letter → Bool) : Bool :=
  f 0 && (k == 0 || (f 1 && (k == 1 || (f 2 && (k == 2 || f 3)))))

def check : ℕ → ℕ → Word → Bool
  | 0, _, w => square w || escape w
  | d+1, k, w => square w || (escape w &&
    branches k (fun c => check d (max k (c.val + 1)) (c :: w)))

theorem equalCounts_iff (u v : Word) :
    equalCounts u v = true ↔ ∀ c, u.count c = v.count c := by
  simp only [equalCounts, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩ c
    rcases letters c with rfl | rfl | rfl | rfl <;> assumption
  · exact fun f => ⟨⟨⟨f 0,f 1⟩,f 2⟩,f 3⟩

theorem starts_iff (w : Word) (n : ℕ) (hn : n+n ≤ w.length) :
    starts w n = true ↔ ∃ h, h ≤ n ∧ AtSquare w 0 h := by
  induction n with
  | zero =>
    simp [starts, AtSquare]
  | succ n ih =>
    rw [starts, Bool.or_eq_true, ih (by omega), or_comm]
    have step : first w (n+1) = true ↔ AtSquare w 0 (n+1) := by
      unfold first
      split
      · next hh => simp [weight_square w 0 _ (Nat.blt_eq.mp hh), hn]
      · simp [equalCounts_iff, atSquare_iff, hn]
    rw [step]
    constructor
    · rintro (h | ⟨i,hi,h⟩)
      · exact ⟨_,le_rfl,h⟩
      · exact ⟨i,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      rcases hi.eq_or_lt with rfl | hi
      · exact Or.inl h
      · exact Or.inr ⟨_, by omega, h⟩

theorem square_iff (w : Word) : square w = true ↔ ∃ h, AtSquare w 0 h := by
  rw [square, starts_iff w _ (by omega)]
  constructor
  · rintro ⟨h,_,hs⟩
    exact ⟨h,hs⟩
  · rintro ⟨h,hs⟩
    exact ⟨h, by have := hs.2.1; omega, hs⟩

theorem avoids_cons {a : Letter} {w : Word}
    (h : square (a :: w) = false) (hw : Avoids w) : Avoids (a :: w) := by
  rintro (_ | i) j bad
  · have := (square_iff _).mpr ⟨j,bad⟩
    simp_all
  · apply hw i j
    rw [atSquare_iff] at bad ⊢
    refine ⟨bad.1, ?_, ?_⟩
    · have b := bad.2.1
      simp only [List.length_cons] at b
      omega
    · simpa [Nat.succ_add] using bad.2.2

theorem clear_avoids (w : Word) (h : clear w = true) : Avoids w := by
  induction w with
  | nil =>
    intro i j hj
    have := hj.1
    have := hj.2.1
    simp only [List.length_nil] at *
    omega
  | cons a w ih =>
    simp only [clear, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact avoids_cons h.1 (ih h.2)

theorem escape_false {w : Word} (hw : Extremal w) : escape w = false := by
  have left (c : Letter) : square (c :: w) = true := by
    by_contra h
    apply hw.2 0 (Nat.zero_le _) c
    simpa [put] using avoids_cons (Bool.not_eq_true _ ▸ h) hw.1
  have right (c : Letter) : clear (w ++ [c]) = false := by
    rw [← Bool.not_eq_true]
    intro h
    apply hw.2 w.length le_rfl c
    simpa [put] using clear_avoids _ h
  have inner : clear (put w 4 (w.headD 0)) = false := by
    rw [← Bool.not_eq_true]
    intro h
    apply hw.2 (min 4 w.length) (min_le_right _ _) (w.headD 0)
    rcases le_total 4 w.length with b | b
    · rw [min_eq_left b]
      exact clear_avoids _ h
    · rw [min_eq_right b]
      simpa [put, List.take_of_length_le b, List.drop_eq_nil_of_le b] using clear_avoids _ h
  simp only [escape, left, right, inner]; rfl

theorem branches_all {k : ℕ} {f : Letter → Bool} (hf : branches k f = true)
    (c : Letter) (hc : c.val ≤ k) : f c = true := by
  simp only [branches, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hf
  rcases letters c with rfl | rfl | rfl | rfl
  · exact hf.1
  · change 1 ≤ k at hc
    exact (hf.2.resolve_left (by omega)).1
  · change 2 ≤ k at hc
    exact ((hf.2.resolve_left (by omega)).2.resolve_left (by omega)).1
  · change 3 ≤ k at hc
    exact (((hf.2.resolve_left (by omega)).2.resolve_left (by omega)).2.resolve_left (by omega))

theorem square_false {u w : Word} (hw : Extremal (u ++ w)) : square w = false := by
  have ha := avoids_factor (u := u) (w := w) (v := []) (by simpa using hw.1)
  rw [← Bool.not_eq_true, square_iff]
  exact fun ⟨j,hj⟩ => ha 0 j hj

theorem sound {d k : ℕ} {w u : Word} (h : check d k w = true)
    (hk : ∀ a ∈ w, a.val < k) (hu : u.length ≤ d) : ¬ Extremal (u ++ w) := by
  induction d generalizing k w u with
  | zero =>
    have : u = [] := List.length_eq_zero_iff.mp (by omega)
    subst u
    intro he
    rw [check, square_false he, escape_false (by simpa using he)] at h
    contradiction
  | succ d ih =>
    intro he
    rw [check, square_false he, Bool.false_or, Bool.and_eq_true] at h
    induction u using List.reverseRecOn with
    | nil =>
      have h' := escape_false (by simpa using he : Extremal w)
      simp [h'] at h
    | append_singleton v a _ =>
      simp only [List.length_append, List.length_singleton, Nat.add_le_add_iff_right] at hu
      simp only [List.append_assoc, List.singleton_append] at he
      have next (b : Letter) (hb : b.val ≤ k) (t : Word) (ht : t.length ≤ d) :
          ¬ Extremal (t ++ b :: w) := by
        apply ih (branches_all h.2 b hb) _ ht
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · have := hk _ hx
          omega
      by_cases ha : a.val ≤ k
      · exact next a ha v hu he
      let b : Letter := ⟨k,by omega⟩
      let p := Equiv.swap a b
      have fixed : w.map p = w := by
        apply (List.map_congr_left (g := fun x => x) ?_).trans (List.map_id' w)
        intro x hx
        have := hk x hx
        have hb : b.val = k := rfl
        exact Equiv.swap_apply_of_ne_of_ne (a := a) (b := b) (x := x)
          (fun e => by have := congrArg Fin.val e; omega)
          (fun e => by have := congrArg Fin.val e; omega)
      apply next b le_rfl (v.map p) (by simpa)
      have pa : p a = b := Equiv.swap_apply_left _ _
      simpa only [List.map_append, List.map_cons, pa, fixed] using he.map_perm p

theorem checked : check 11 0 [] = true := by decide +kernel

end Minimum

theorem Extremal.length_ge {w : Word} (hw : Extremal w) : 12 ≤ w.length := by
  by_contra! h
  exact Minimum.sound (u := w) Minimum.checked (by simp) (by omega) (by simpa using hw)

theorem Spectrum.length_ge {n : ℕ} (h : Spectrum n) : 12 ≤ n := by
  obtain ⟨w,rfl,hw⟩ := h
  exact hw.length_ge

end ProofLab.Abelian
