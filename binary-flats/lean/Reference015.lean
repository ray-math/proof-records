import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup

/-!
Retrospective reference statements for “Binary flats at the critical growth rate”,
independently restated from the manuscript before writing the comparison proofs.
-/

noncomputable section
open Filter
open scoped ENNReal

namespace Reference015

/-- A labelled finite simple matroid. -/
structure Object where
  n : ℕ
  M : Matroid (Fin n)
  ground : M.E = Set.univ
  simple : ∀ C, M.IsCircuit C → 3 ≤ C.ncard

abbrev Family := Set Object

def Iso (A B : Object) : Prop :=
  ∃ e : Fin A.n ≃ Fin B.n, ∀ I, A.M.Indep I ↔ B.M.Indep (e '' I)

def isoClass (A : Object) : Family := {B | Iso A B}

def FiniteUpToIso (F : Family) : Prop := (isoClass '' F).Finite

def IsoClosed (F : Family) : Prop := ∀ A ∈ F, ∀ B, Iso A B → B ∈ F

/-- A is isomorphic to a restriction of B to a flat. -/
def FlatCopy (A B : Object) : Prop :=
  ∃ e : Fin A.n ↪ Fin B.n, B.M.IsFlat (Set.range e) ∧
    ∀ I, A.M.Indep I ↔ B.M.Indep (e '' I)

def Hereditary (F : Family) : Prop :=
  IsoClosed F ∧ ∀ B ∈ F, ∀ A, FlatCopy A B → A ∈ F

def MinimalInfinite (F : Family) : Prop :=
  Hereditary F ∧ ¬ FiniteUpToIso F ∧
    ∀ G : Family, Hereditary G → G ⊂ F → FiniteUpToIso G

def rank (A : Object) : ℕ := A.M.exists_isBase.choose.ncard

def UnboundedRank (F : Family) : Prop := ∀ k, ∃ A ∈ F, k ≤ rank A

def PointBounds (F : Family) : Prop :=
  ∀ k, ∃ L, ∀ A ∈ F, rank A = k → A.n ≤ L

/-- Natural supremum on rank slices. The statements below assume point bounds
or minimal infinitude, which implies them by the argument in Section 4. -/
def growth (F : Family) (k : ℕ) : ℕ := sSup {n | ∃ A ∈ F, rank A = k ∧ A.n = n}

def rate (F : Family) : ℝ≥0∞ :=
  liminf (fun k : ℕ => ENNReal.ofReal ((growth F k : ℝ) ^ (k : ℝ)⁻¹)) atTop

def ratio (F : Family) : ℝ≥0∞ :=
  liminf (fun k : ℕ => ENNReal.ofReal ((growth F k : ℝ) / 2 ^ k)) atTop

def Avoids (F : Family) : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ ∀ A ∈ F, ¬ ∃ X, A.M.IsFlat X ∧ A.M.Indep X ∧ X.ncard = m

/-- Columns are the characteristic vectors of all subsets satisfying p. -/
def Model (k : ℕ) (p : Finset (Fin k) → Prop) (A : Object) : Prop :=
  ∃ e : Fin A.n ≃ {s // p s}, ∀ I, A.M.Indep I ↔
    LinearIndepOn (ZMod 2)
      (fun t : {s // p s} => fun i : Fin k => if i ∈ t.val then (1 : ZMod 2) else 0)
      (e '' I)

/-- Rank zero gives the empty matroid in each of these classes. -/
def free : Family := {A | ∃ k, Model k (fun s => s.card = 1) A}

def projective : Family := {A | ∃ k, Model k (fun s => s.Nonempty) A}

def affine : Family := {A | ∃ k, Model k (fun s => Odd s.card) A}

def Classification : Prop :=
  ∀ F : Family, MinimalInfinite F → rate F ≤ 2 →
    F = free ∨ F = projective ∨ F = affine

def Corollary : Prop :=
  ∀ F : Family, Hereditary F → UnboundedRank F → PointBounds F → rate F ≤ 2 →
    Avoids F → affine ⊆ F ∨ projective ⊆ F

def LowerBound : Prop :=
  ∀ F : Family, MinimalInfinite F → F ≠ free → 1 / 2 ≤ ratio F

def Equality : Prop :=
  ∀ F : Family, MinimalInfinite F → F ≠ free → (ratio F = 1 / 2 ↔ F = affine)

def Attainment : Prop :=
  MinimalInfinite affine ∧ affine ≠ free ∧ ratio affine = 1 / 2

/-- Lemma 3, including the extension to nonsimple finite matroids.
The support is given by the hyperplane test in Section 2. Its image forgets
multiplicities. The binary representation only needs finitely many rows. -/
def Lemma3 : Prop :=
  ∀ d L : ℕ, 2 ≤ d → d ≤ L →
  ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
  ∀ {α : Type} [Finite α] (M : Matroid α) (B : Set α),
    M.E = Set.univ → M.IsBase B → N ≤ B.ncard →
    let r := ((fun x => {b ∈ B | x ∉ M.closure (B \ {b})}) '' M.E).ncard
    L < r →
    (∀ F, M.IsFlat F → (∃ I, M.IsBasis I F ∧ I.ncard = d) → F.ncard ≤ L) →
    (M.E.ncard : ℝ) ≤ 2 ^ B.ncard * Real.exp (ε * B.ncard) →
    (2 : ℝ) ^ B.ncard * Real.exp (-(ε * B.ncard)) ≤ (r : ℝ) - L →
    ∃ F, M.IsFlat F ∧ (∃ I, M.IsBasis I F ∧ I.ncard = d) ∧
      ∃ v : ↥F → (Finset ↥F → ZMod 2), ∀ X : Set ↥F,
        M.Indep (Subtype.val '' X) ↔ LinearIndepOn (ZMod 2) v X

end Reference015
