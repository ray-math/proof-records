import ProofLab.Abelian.Words
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A separation lemma for three cuts. It also allows a translated first block. -/
namespace ProofLab.Abelian

theorem total_mass (w : Word) :
    mass w 0 + mass w 1 + mass w 2 + mass w 3 = (w.length : ℤ) := by
  induction w with
  | nil => simp
  | cons a l ih =>
    fin_cases a <;> simp [mass] at ih ⊢ <;> omega

theorem total_pref (w : Word) {i : ℕ} (hi : i ≤ w.length) :
    pref w i 0 + pref w i 1 + pref w i 2 + pref w i 3 = (i : ℤ) := by
  simpa [pref, Nat.min_eq_left hi] using total_mass (w.take i)

theorem no_progression {w : Word} (ha : Avoids w) {i j k : ℕ}
    (hi : i ≤ w.length) (hj : j ≤ w.length) (hk : k ≤ w.length) (hlt : i < k)
    (ap : pref w i + pref w k = pref w j + pref w j) : False := by
  have eq : i+k = j+j := by
    have h := congrArg (fun f : Vec => f 0 + f 1 + f 2 + f 3) ap
    simp only [Pi.add_apply] at h
    have p := total_pref w hi
    have q := total_pref w hj
    have r := total_pref w hk
    omega
  apply ha i (j-i)
  rw [AtSquare, show i + (j-i) = j by omega, show j + (j-i) = k by omega]
  exact ⟨by omega, hk, ap⟩

/-- D is the linear transform of prefix vectors. A complete ordinary block
maps to m times the corresponding source unit vector. -/
structure Scale where
  D : Vec →+ Vec
  m : ℤ
  positive : 0 < m

def Scale.scale (s : Scale) (v : Vec) : Vec := fun c => s.m * v c

theorem Scale.add (s : Scale) (v w : Vec) : s.scale (v + w) = s.scale v + s.scale w := by
  funext c
  exact mul_add _ _ _

theorem Scale.inj (s : Scale) : Function.Injective s.scale := by
  intro a b h
  exact funext fun c => Int.eq_of_mul_eq_mul_left s.positive.ne' (congrFun h c)

/-- (letter, transformed local prefix). -/
abbrev Cut := Letter × Vec

def change (s : Scale) (x : Cut) (b : Bool) : Vec :=
  if b then s.scale (mass [x.1]) else 0

def compatible (s : Scale) (x y z : Cut) : Prop :=
  s.m ∣ x.2 0 + z.2 0 - y.2 0 - y.2 0

def rounds (s : Scale) (x y z : Cut) : Prop :=
  ∃ a b c : Bool, (x.2 - change s x a) + (z.2 - change s z c) =
    (y.2 - change s y b) + (y.2 - change s y b)

def Matches (s : Scale) (w : Word) (i : ℕ) (p : Vec) (x : Cut) : Prop :=
  ∃ hi : i < w.length, x.1 = w[i] ∧ p = s.scale (pref w i) + x.2

theorem Matches.step {s : Scale} {w : Word} {i : ℕ} {p : Vec} {x : Cut}
    (h : Matches s w i p x) (b : Bool) :
    ∃ r ≤ w.length, i ≤ r ∧ r ≤ i+1 ∧
      p = s.scale (pref w r) + (x.2 - change s x b) := by
  obtain ⟨hi,hx,hp⟩ := h
  cases b with
  | false => exact ⟨i,hi.le,le_rfl,by omega,by simpa [change] using hp⟩
  | true =>
    refine ⟨i+1,hi,by omega,le_rfl,?_⟩
    rw [hp, show pref w (i+1) = pref w i + mass [x.1] by
        rw [hx, pref, pref, List.take_succ_eq_append_getElem hi, mass_append], s.add]
    simp only [change, ite_true]
    abel

theorem matches_compatible {s : Scale} {w : Word} {i j k : ℕ}
    {p q r : Vec} {x y z : Cut}
    (a : Matches s w i p x) (b : Matches s w j q y) (c : Matches s w k r z)
    (ap : p + r = q + q) : compatible s x y z := by
  obtain ⟨_,_,rfl⟩ := a
  obtain ⟨_,_,rfl⟩ := b
  obtain ⟨_,_,rfl⟩ := c
  have h := congrFun ap 0
  simp only [Pi.add_apply, Scale.scale] at h
  refine ⟨pref w j 0 + pref w j 0 - pref w i 0 - pref w k 0, ?_⟩
  simp only [mul_add, mul_sub]
  omega

theorem descent {s : Scale} {w : Word} {i j k : ℕ}
    {p q r : Vec} {x y z : Cut} (ha : Avoids w) (sep : i+1 < k)
    (a : Matches s w i p x) (b : Matches s w j q y) (c : Matches s w k r z)
    (ap : p + r = q + q) (hr : rounds s x y z) : False := by
  obtain ⟨u,v,t,he⟩ := hr
  obtain ⟨i',hi,_,hu,hp⟩ := a.step u
  obtain ⟨j',hj,_,_,hq⟩ := b.step v
  obtain ⟨k',hk,hl,_,hr'⟩ := c.step t
  apply no_progression ha hi hj hk (show i' < k' by omega)
  apply s.inj
  rw [s.add, s.add]
  rw [hp,hq,hr', add_add_add_comm (s.scale (pref w i')),
      add_add_add_comm (s.scale (pref w j')) _ (s.scale (pref w j')), he] at ap
  exact add_right_cancel ap

end ProofLab.Abelian
