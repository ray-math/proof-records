import Mathlib.Data.List.Count
import Mathlib.Data.Set.Card

/-!
Reference statements for Ter-Saakov and Zhang, Conjecture 4.2, and the
length and counting statements in the 017 notes. Factors and insertion
gaps are specified by list concatenation throughout.
-/
namespace ProofLab.Abelian.Reference017

abbrev Text := List (Fin 4)

/-- A contiguous factor made of two adjacent nonempty anagrams.
The parameter is the length of the entire factor. -/
def Square (w : Text) (len : ℕ) : Prop :=
  ∃ u x y v : Text, w = u ++ x ++ y ++ v ∧ x ≠ [] ∧ y ≠ [] ∧
    x.length = y.length ∧ (∀ c : Fin 4, x.count c = y.count c) ∧
    (x ++ y).length = len

def Free (w : Text) : Prop := ∀ len, ¬ Square w len

/-- Either side of the split may be empty. -/
def Extreme (w : Text) : Prop :=
  Free w ∧ ∀ u v : Text, w = u ++ v → ∀ c : Fin 4, ∃ len, Square (u ++ [c] ++ v) len

def Bounded (b : ℕ) (w : Text) : Prop :=
  Free w ∧ ∀ u v : Text, w = u ++ v → ∀ c : Fin 4, ∃ len ≤ b, Square (u ++ [c] ++ v) len

def Conjecture : Prop := ∀ N : ℕ, ∃ w : Text, N ≤ w.length ∧ Extreme w

def Expansion : Prop :=
  ∀ w : Text, 2 ≤ w.length → Free w → ∃ v : Text, v.length = 85 * w.length ∧ Bounded 14 v

def Iteration : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ v : Text, v.length = 2 * 85^r ∧ Bounded 14 v

def Lengths : Prop := ∀ n : ℕ, (∃ w : Text, w.length = n ∧ Extreme w) ↔ 12 ≤ n

def ShortLengths : Prop :=
  ∀ n : ℕ, 171 ≤ n → ∃ w : Text, w.length = n ∧ Bounded 30 w

/-- Words are counted with their given labels and orientation. -/
noncomputable def total (n : ℕ) (P : Text → Prop) : ℕ :=
  {w : Text | w.length = n ∧ P w}.ncard

/-- Clear the fractional exponent by taking the 108th power. -/
def Growth : Prop :=
  ∀ n : ℕ, 12 ≤ n → 12^n ≤ (12 * total n Extreme)^108

def ShortGrowth : Prop :=
  ∀ n : ℕ, 219 ≤ n →
    let k := (n + 108) / 109
    let lower := 12^(k-1) * total k Free
    lower ≤ total n (Bounded 40) ∧ 12^n ≤ (12 * lower)^108

end ProofLab.Abelian.Reference017
