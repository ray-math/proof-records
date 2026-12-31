import ProofLab.GeGrowth.Support
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Ring.Parity

/-! # Binary geometry patterns from a homogeneous support spectrum

A binary simplex code has constant weight on nonzero words. Adding a
shared core shifts exactly the words indexed by odd sets. No additive
combinatorics theorem is needed for this step.
-/

namespace ProofLab.GeGrowth
open Finset

variable {k : ℕ}

private def flipBit (i : Fin k) (X : Finset (Fin k)) :=
  if i ∈ X then X.erase i else insert i X

private theorem flipBit_involutive (i : Fin k) : Function.Involutive (flipBit i) := by
  intro X
  by_cases hi : i ∈ X <;> simp [flipBit, hi]

private theorem flipBit_odd {X : Finset (Fin k)} {i : Fin k} (hi : i ∈ X)
    (Y : Finset (Fin k)) :
    Odd #(X ∩ Y) ↔ ¬ Odd #(X ∩ flipBit i Y) := by
  rw [Nat.odd_iff, Nat.odd_iff]
  by_cases h : i ∈ Y
  · have hx : X ∩ flipBit i Y = (X ∩ Y).erase i := by
      ext j
      simp [flipBit, h]
      tauto
    rw [hx]
    have := card_erase_add_one (mem_inter.mpr ⟨hi,h⟩)
    omega
  · have hx : X ∩ flipBit i Y = insert i (X ∩ Y) := by
      ext j
      simp [flipBit, h]
      by_cases he : j = i <;> simp [he, hi]
    rw [hx, card_insert_of_notMem (by simp [h])]
    omega

/-- Half of all k-bit columns meet any fixed nonempty subset oddly. -/
theorem simplex_half {X : Finset (Fin k)} (hX : X.Nonempty) :
    #{v : Finset (Fin k) | Odd #(X ∩ v)} = 2 ^ (k-1) := by
  obtain ⟨i, hi⟩ := hX
  have he : #{v : Finset (Fin k) | Odd #(X ∩ v)} =
      #{v : Finset (Fin k) | ¬ Odd #(X ∩ v)} := by
    apply card_bijective (flipBit i) (flipBit_involutive i).bijective
    intro v
    simpa only [mem_filter, mem_univ, true_and] using flipBit_odd hi v
  have h := card_filter_add_card_filter_not
    (s := univ) (fun v : Finset (Fin k) => Odd #(X ∩ v))
  rw [← he, card_univ, Fintype.card_finset, Fintype.card_fin] at h
  cases k with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [pow_succ] at h
    rw [Nat.succ_sub_one]
    omega

/-- Symmetric difference of the blocks indexed by X. -/
def xorBlock {E : Type*} [Fintype E] [DecidableEq E]
    (B : Fin k → Finset E) (X : Finset (Fin k)) : Finset E :=
  univ.filter fun a => Odd ((X.filter fun i => a ∈ B i).card)

private abbrev Col (k t : ℕ) := Finset (Fin k) ⊕ Fin t

private def ones {t : ℕ} : Col k t → Finset (Fin k)
  | .inl v => v
  | .inr _ => univ

private theorem simplex_weight (t : ℕ) {X : Finset (Fin k)} (hX : X.Nonempty) :
    #(univ.filter fun v : Col k t => Odd #(X ∩ ones v)) =
    2 ^ (k - 1) + (if Odd #X then t else 0) := by
  have h :
      (univ.filter fun v : Col k t => Odd #(X ∩ ones v)) =
      (univ.filter fun v : Finset (Fin k) => Odd #(X ∩ v)).disjSum
        (if Odd #X then (univ : Finset (Fin t)) else ∅) := by
    ext i
    rw [mem_filter]
    cases i with
    | inl v => simp [ones]
    | inr v => by_cases ho : Odd #X <;> simp [ones, ho]
  rw [h, card_disjSum, simplex_half hX]
  split <;> simp

private theorem simplex_rows (k t : ℕ)
    (E : Type*) [Fintype E] [DecidableEq E] (T : Finset E) (hT : #T = 2 ^ k + t) :
    ∃ B : Fin k → Finset E, (∀ i, B i ⊆ T) ∧ ∀ X : Finset (Fin k), X.Nonempty →
      (xorBlock B X).Nonempty ∧ xorBlock B X ⊆ T ∧
      #(xorBlock B X) = 2 ^ (k - 1) + (if Odd #X then t else 0) := by
  let e : Col k t ≃ ↥T := Fintype.equivOfCardEq (by simp [Col, hT])
  let f : Col k t ↪ E :=
    ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective⟩
  let B : Fin k → Finset E := fun i => (univ.filter fun v : Col k t => i ∈ ones v).map f
  refine ⟨B, ?_, ?_⟩
  · intro i a h
    obtain ⟨v, _, rfl⟩ := mem_map.mp h
    exact (e v).property
  intro X hX
  have he : xorBlock B X = (univ.filter fun v : Col k t => Odd #(X ∩ ones v)).map f := by
    ext a
    by_cases hin : ∃ v, f v = a
    · obtain ⟨v, rfl⟩ := hin
      have hv (i : Fin k) : f v ∈ B i ↔ i ∈ ones v := by
        unfold B
        rw [Finset.mem_map']
        simp
      simp only [xorBlock, mem_filter, mem_univ, true_and, hv, filter_mem_eq_inter,
        Finset.mem_map']
    · have ha : ∀ i, a ∉ B i := by
        intro i hi
        obtain ⟨v, _, hv⟩ := mem_map.mp hi
        exact hin ⟨v, hv⟩
      have hno : a ∉ (univ.filter fun v : Col k t => Odd #(X ∩ ones v)).map f := by
        intro h
        obtain ⟨v, _, hv⟩ := mem_map.mp h
        exact hin ⟨v,hv⟩
      simp [xorBlock, ha, hno]
  rw [he, card_map, simplex_weight t hX]
  refine ⟨card_pos.mp ?_, ?_, rfl⟩
  · rw [card_map, simplex_weight t hX]
    exact Nat.add_pos_left (Nat.two_pow_pos _) _
  · intro a ha
    obtain ⟨v, _, rfl⟩ := mem_map.mp ha
    exact (e v).property

/-- Every unbounded size spectrum yields either the complete projective
or the complete affine pattern. If the simplex weight is excluded, attach
a shared core to lift the odd words to some larger allowed weight. -/
theorem simplex_blocks {S : Set ℕ} (hS : ∀ N, ∃ s ∈ S, N ≤ s) (k : ℕ) :
    ∃ n : ℕ, ∃ pg : Bool, ∀ (E : Type*) [Fintype E] [DecidableEq E] (T : Finset E),
    T.card = n → ∃ B : Fin k → Finset E, (∀ i, B i ⊆ T) ∧
    ∀ X : Finset (Fin k), X.Nonempty → (xorBlock B X).Nonempty ∧ xorBlock B X ⊆ T ∧
      ((xorBlock B X).card ∈ S ↔ pg = true ∨ Odd X.card) := by
  by_cases h : 2 ^ (k - 1) ∈ S
  · refine ⟨2 ^ k + 0, true, ?_⟩
    intro E _ _ T hT
    obtain ⟨B, hb, hB⟩ := simplex_rows k 0 E T hT
    refine ⟨B, hb, ?_⟩
    intro X hX
    obtain ⟨h1, h2, h3⟩ := hB X hX
    exact ⟨h1, h2, by simp [h3, h]⟩
  obtain ⟨s, hs, hle⟩ := hS (2 ^ (k - 1))
  refine ⟨2 ^ k + (s - 2 ^ (k - 1)), false, ?_⟩
  intro E _ _ T hT
  obtain ⟨B, hb, hB⟩ := simplex_rows k _ E T hT
  refine ⟨B, hb, ?_⟩
  intro X hX
  obtain ⟨h1, h2, h3⟩ := hB X hX
  refine ⟨h1, h2, ?_⟩
  by_cases ho : Odd #X <;> simp [h3, ho, h, Nat.add_sub_of_le hle, hs]

end ProofLab.GeGrowth
