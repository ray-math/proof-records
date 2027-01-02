import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Colourings by symmetric 2-plexes, and the 2-plexes built from transversals

A partition of the addition table of a finite abelian group `G` is given by a colouring
`c : G → G → κ`. We write `SP G` if there is a symmetric `c` for which every colour occurs exactly
twice in each row and exactly twice on each symbol. `T_row` and `T_sym` are Lemma 2 of the paper.
-/

namespace ProofLab.SymmPlex

open Finset

/-- A partition of the addition table into symmetric 2-plexes, one for each colour. -/
def SP (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (c : G → G → κ),
    (∀ x y, c x y = c y x) ∧
    (∀ k x, (univ.filter fun y => c x y = k).card = 2) ∧
    (∀ k s, (univ.filter fun x => c x (s - x) = k).card = 2)

/-- `G` has a complete mapping. It gives a partition of the addition table into transversals. -/
def CM (G : Type) [AddCommGroup G] : Prop :=
  ∃ θ : G → G, Function.Bijective θ ∧ Function.Bijective fun x => x + θ x

section
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- It suffices to check the conditions for the colours in `V`, which contains all colours used. -/
theorem SP.of_valid {κ : Type} [Fintype κ] [DecidableEq κ] (V : κ → Prop) [DecidablePred V]
    (c : G → G → κ) (hV : ∀ x y, V (c x y)) (hs : ∀ x y, c x y = c y x)
    (hr : ∀ k, V k → ∀ x, (univ.filter fun y => c x y = k).card = 2)
    (ht : ∀ k, V k → ∀ s, (univ.filter fun x => c x (s - x) = k).card = 2) : SP G := by
  refine ⟨{k // V k}, inferInstance, inferInstance, fun x y => ⟨c x y, hV x y⟩, ?_, ?_, ?_⟩
  · intro x y; exact Subtype.ext (hs x y)
  · rintro ⟨k, hk⟩ x
    simpa [Subtype.ext_iff] using hr k hk x
  · rintro ⟨k, hk⟩ s
    simpa [Subtype.ext_iff] using ht k hk s

/-- Transport along an isomorphism. -/
theorem SP.congr {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H] (e : G ≃+ H)
    (h : SP G) : SP H := by
  obtain ⟨κ, i1, i2, c, hs, hr, ht⟩ := h
  refine ⟨κ, i1, i2, fun x y => c (e.symm x) (e.symm y), fun x y => hs _ _, ?_, ?_⟩
  · intro k x
    rw [← hr k (e.symm x)]
    exact card_bij (fun y _ => e.symm y) (by simp) (by simp) (fun y hy => ⟨e y, by simpa using hy, by simp⟩)
  · intro k s
    rw [← ht k (e.symm s)]
    exact card_bij (fun y _ => e.symm y) (by simp) (by simp) (fun y hy => ⟨e y, by simpa using hy, by simp⟩)

end

theorem CM.congr {G H : Type} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) (h : CM G) :
    CM H := by
  obtain ⟨θ, h1, h2⟩ := h
  refine ⟨fun x => e (θ (e.symm x)), e.bijective.comp (h1.comp e.symm.bijective), ?_⟩
  have : (fun x => x + e (θ (e.symm x))) = e ∘ (fun x => x + θ x) ∘ e.symm := by
    funext x; simp
  rw [this]
  exact e.bijective.comp (h2.comp e.symm.bijective)

theorem CM.prod {G H : Type} [AddCommGroup G] [AddCommGroup H] (hG : CM G) (hH : CM H) :
    CM (G × H) := by
  obtain ⟨θ, h1, h2⟩ := hG
  obtain ⟨φ, h3, h4⟩ := hH
  exact ⟨Prod.map θ φ, h1.prodMap h3, h2.prodMap h4⟩

/-! ### Transversal colours for the cells with nonzero difference -/

section Trans
variable {H A : Type} [AddCommGroup H] [AddCommGroup A] [DecidableEq H] [DecidableEq A]

/-- The difference, oriented by `pos`, and the index of the transversal. -/
def T (θ : H → H) (pos : A → Prop) [DecidablePred pos] (x y : H × A) : A × H :=
  if pos (y.2 - x.2) then (y.2 - x.2, y.1 - θ x.1) else (x.2 - y.2, x.1 - θ y.1)

/-- `pos` selects exactly one of `d` and `-d` for every nonzero `d`. -/
def Half (pos : A → Prop) : Prop := ∀ d, d ≠ 0 → (pos d ↔ ¬ pos (-d))

variable {θ : H → H} {pos : A → Prop} [DecidablePred pos]

theorem T_symm (hp : Half pos) {x y : H × A} (h : x.2 ≠ y.2) : T θ pos x y = T θ pos y x := by
  have h1 := hp (y.2 - x.2) (sub_ne_zero.2 h.symm)
  rw [neg_sub] at h1
  unfold T
  by_cases h2 : pos (y.2 - x.2)
  · rw [ite_eq_left h2, ite_eq_right (h1.1 h2)]
  · rw [ite_eq_right h2, ite_eq_left (not_not.1 (fun h3 => h2 (h1.2 h3)))]

theorem T_pos (hp : Half pos) {x y : H × A} (h : x.2 ≠ y.2) : pos (T θ pos x y).1 := by
  have h1 := hp (y.2 - x.2) (sub_ne_zero.2 h.symm)
  rw [neg_sub] at h1
  unfold T
  by_cases h2 : pos (y.2 - x.2)
  · rw [ite_eq_left h2]; exact h2
  · rw [ite_eq_right h2]; exact not_not.1 (fun h3 => h2 (h1.2 h3))

theorem T_eq_iff (hp : Half pos) {x y : H × A} (h : x.2 ≠ y.2) {d : A} {c : H} (hd : pos d) :
    T θ pos x y = (d, c) ↔
      (y.2 = x.2 + d ∧ y.1 = θ x.1 + c) ∨ (x.2 = y.2 + d ∧ x.1 = θ y.1 + c) := by
  have h1 := hp (y.2 - x.2) (sub_ne_zero.2 h.symm)
  rw [neg_sub] at h1
  unfold T
  by_cases h2 : pos (y.2 - x.2)
  · rw [ite_eq_left h2, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; left; simp
    · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
      · rw [h3, h4]; simp
      · exact absurd (by rw [h3]; simpa using hd) (h1.1 h2)
  · rw [ite_eq_right h2, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; right; simp
    · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
      · exact absurd (by rw [h3]; simpa using hd) h2
      · rw [h3, h4]; simp

variable [Fintype H] [Fintype A]

theorem pos_ne_neg (hp : Half pos) {d : A} (h0 : d ≠ 0) : d ≠ -d := by
  intro h
  have := hp d h0
  rw [← h] at this
  by_cases h1 : pos d
  · exact this.1 h1 h1
  · exact h1 (this.2 h1)

theorem T_row (hθ : Function.Bijective θ) (hp : Half pos) {d : A} (hd : pos d) (h0 : d ≠ 0)
    (c : H) (x : H × A) :
    (univ.filter fun y : H × A => x.2 ≠ y.2 ∧ T θ pos x y = (d, c)).card = 2 := by
  obtain ⟨b, hb⟩ := hθ.2 (x.1 - c)
  rw [card_eq_two]
  refine ⟨(θ x.1 + c, x.2 + d), (b, x.2 - d), ?_, ?_⟩
  · intro h
    have h2 := (Prod.ext_iff.1 h).2
    simp only [sub_eq_add_neg] at h2
    exact pos_ne_neg hp h0 (add_left_cancel h2)
  · ext y
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rcases (T_eq_iff hp h1 hd).1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · left; exact Prod.ext h4 h3
      · right
        refine Prod.ext (hθ.1 ?_) ?_
        · rw [hb, h4]; simp
        · rw [h3]; simp
    · rintro (rfl | rfl)
      · have h1 : x.2 ≠ x.2 + d := fun h => h0 (by simpa using h.symm)
        exact ⟨h1, (T_eq_iff hp h1 hd).2 (Or.inl ⟨rfl, rfl⟩)⟩
      · have h1 : x.2 ≠ x.2 - d := fun h => h0 (by simpa using h.symm)
        exact ⟨h1, (T_eq_iff hp h1 hd).2 (Or.inr ⟨by simp, by simp [hb]⟩)⟩

theorem T_sym (hθ : Function.Bijective fun x => x + θ x) (hp : Half pos)
    (h2 : Function.Bijective fun a : A => a + a) {d : A} (hd : pos d) (h0 : d ≠ 0)
    (c : H) (s : H × A) :
    (univ.filter fun x : H × A => x.2 ≠ (s - x).2 ∧ T θ pos x (s - x) = (d, c)).card = 2 := by
  obtain ⟨a, ha⟩ := hθ.2 (s.1 - c)
  obtain ⟨u, hu⟩ := h2.2 (s.2 - d)
  simp only at ha hu
  have key : ∀ x : H × A, x.2 ≠ (s - x).2 → (T θ pos x (s - x) = (d, c) ↔
      x = (a, u) ∨ s - x = (a, u)) := by
    intro x h1
    rw [T_eq_iff hp h1 hd]
    have hstep : ∀ z w : H × A, z + w = s →
        ((w.2 = z.2 + d ∧ w.1 = θ z.1 + c) ↔ z = (a, u)) := by
      intro z w hzw
      have e1 : w.1 = s.1 - z.1 := by rw [← hzw]; simp
      have e2 : w.2 = s.2 - z.2 := by rw [← hzw]; simp
      rw [e1, e2]
      constructor
      · rintro ⟨h3, h4⟩
        refine Prod.ext (hθ.1 ?_) (h2.1 ?_)
        · simp only; rw [ha, sub_eq_iff_eq_add.1 h4]; abel
        · simp only; rw [hu, sub_eq_iff_eq_add.1 h3]; abel
      · rintro rfl
        simp only
        constructor
        · rw [← sub_eq_zero]
          have : s.2 - u - (u + d) = s.2 - d - (u + u) := by abel
          rw [this, hu, sub_self]
        · rw [← sub_eq_zero]
          have : s.1 - a - (θ a + c) = s.1 - c - (a + θ a) := by abel
          rw [this, ha, sub_self]
    rw [hstep x (s - x) (by abel), hstep (s - x) x (by abel)]
  have hne : u ≠ s.2 - u := by
    intro h
    have h3 : u + u = s.2 := by nth_rw 2 [h]; abel
    rw [h3] at hu
    exact h0 (by simpa using hu.symm)
  rw [card_eq_two]
  refine ⟨(a, u), s - (a, u), ?_, ?_⟩
  · intro h; exact hne (Prod.ext_iff.1 h).2
  · ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, h3⟩
      rcases (key x h1).1 h3 with h | h
      · exact Or.inl h
      · right; rw [← h]; abel
    · rintro (rfl | rfl)
      · exact ⟨hne, (key _ hne).2 (Or.inl rfl)⟩
      · have h1 : (s - (a, u)).2 ≠ (s - (s - (a, u))).2 := by
          rw [sub_sub_cancel]; exact hne.symm
        exact ⟨h1, (key _ h1).2 (Or.inr (by abel))⟩

end Trans

end ProofLab.SymmPlex
