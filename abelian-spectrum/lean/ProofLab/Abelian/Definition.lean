import Mathlib.Data.List.Count
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Vector
import Mathlib.SetTheory.Cardinal.Finite

/-! Four-letter abelian squares and one-letter insertions, including both ends. -/
namespace ProofLab.Abelian

abbrev Letter := Fin 4
abbrev Word := List Letter
abbrev Vec := Letter → ℤ

def mass (w : Word) : Vec := fun c => (w.count c : ℤ)

def pref (w : Word) (i : ℕ) : Vec := mass (w.take i)

def AtSquare (w : Word) (i h : ℕ) : Prop :=
  0 < h ∧ i + h + h ≤ w.length ∧
    pref w i + pref w (i+h+h) = pref w (i+h) + pref w (i+h)

def Avoids (w : Word) : Prop := ∀ i h, ¬ AtSquare w i h

def put (w : Word) (i : ℕ) (c : Letter) : Word :=
  w.take i ++ c :: w.drop i

def Locked (w : Word) (i b : ℕ) : Prop :=
  ∀ c : Letter, ∃ j h, AtSquare (put w i c) j h ∧ h+h ≤ b

def Short (w : Word) (b : ℕ) : Prop :=
  Avoids w ∧ ∀ i ≤ w.length, Locked w i b

def Extremal (w : Word) : Prop :=
  Avoids w ∧ ∀ i ≤ w.length, ∀ c : Letter, ¬ Avoids (put w i c)

def Spectrum (n : ℕ) : Prop := ∃ w : Word, w.length = n ∧ Extremal w

abbrev ClassAt (P : Word → Prop) (n : ℕ) := {w : Word // w.length = n ∧ P w}

noncomputable def number (P : Word → Prop) (n : ℕ) := Nat.card (ClassAt P n)

def Growth (n : ℕ) : Prop :=
  12^n ≤ (12 * number Extremal n)^108

def ShortGrowth (n : ℕ) : Prop :=
  let k := (n+108)/109
  12^(k-1) * number Avoids k ≤ number (fun w => Short w 40) n ∧
  12^n ≤ (12 * (12^(k-1) * number Avoids k))^108

end ProofLab.Abelian
