import ProofLab.Abelian.Rounding
import Mathlib.Data.Int.ModEq

/-! A finite certificate for the rounding condition.

Store the residues of twice the middle cut and of the last cut in two bit sets.
For a fixed first cut, shift the middle mask cyclically and intersect with the
last mask. The one bits are exactly the last residues that need attention.
For each of these residues check all cuts, since several can have one key.
Neither the lists of candidate residues nor the search trees are trusted. -/
namespace ProofLab.Abelian.RoundCheck

def key (m : ℕ) (x : Cut) := (x.2 0 % (m : ℤ)).toNat

def twice (m : ℕ) (x : Cut) := ((x.2 0 + x.2 0) % (m : ℤ)).toNat

variable {s : Scale} {m : ℕ} {x y z : Cut}

theorem key_lt (hm : 0 < m) (x : Cut) : key m x < m := by
  have h := Int.emod_lt_of_pos (x.2 0) (show (0 : ℤ) < m by omega)
  unfold key
  omega

theorem compatible_key (hs : s.m = m) (h : compatible s x y z) :
    twice m y = (key m x + key m z) % m := by
  have hm : (0 : ℤ) < m := hs ▸ s.positive
  unfold compatible at h
  rw [hs, sub_sub] at h
  have he := Int.modEq_iff_dvd.mpr h
  unfold Int.ModEq at he
  unfold key twice
  rw [he, Int.add_emod]
  have hx := Int.emod_nonneg (x.2 0) hm.ne'
  have hz := Int.emod_nonneg (z.2 0) hm.ne'
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne'), Int.natCast_emod, Int.natCast_add,
    Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hz]

def mask : List ℕ → ℕ
  | [] => 0
  | r :: rs => (1 <<< r) ||| mask rs

theorem bit_mask (i : ℕ) (rs : List ℕ) : (mask rs).testBit i = true ↔ i ∈ rs := by
  induction rs with
  | nil => simp [mask]
  | cons r rs ih =>
    rw [mask, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons, Nat.testBit_shiftLeft]
    by_cases h : i = r
    · simp [h]
    by_cases h' : i ≥ r
    · have e : (1 : ℕ).testBit (i-r) = false :=
        Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      simp [h, e]
    simp [h, h']

def intersect (m a b k : ℕ) := ((a ||| (a <<< m)) >>> k) &&& b

theorem bit_intersect {a b k r : ℕ} (hk : k < m) (hr : r < m)
    (ha : a.testBit ((k + r) % m) = true) (hb : b.testBit r = true) :
    (intersect m a b k).testBit r = true := by
  rw [intersect, Nat.testBit_and, hb, Bool.and_true, Nat.testBit_shiftRight,
    Nat.testBit_or, Bool.or_eq_true]
  by_cases h : k + r < m
  · left
    rwa [Nat.mod_eq_of_lt h] at ha
  right
  have ge : k + r ≥ m := by omega
  rw [Nat.mod_eq_sub_mod ge, Nat.mod_eq_of_lt (show k+r-m < m by omega)] at ha
  simp [Nat.testBit_shiftLeft, ge, ha]

/-- An untrusted index, with no restrictions on balance or ordering. -/
inductive Index
  | leaf (xs : List Cut)
  | node (pivot : ℕ) (lo hi : Index)

def Index.get : Index → ℕ → List Cut
  | leaf xs, _ => xs
  | node k lo hi, i => if i < k then lo.get i else hi.get i

def same (v w : Vec) : Bool :=
  v 0 == w 0 && v 1 == w 1 && v 2 == w 2 && v 3 == w 3

theorem eq_of_same {v w : Vec} (h : same v w = true) : v = w := by
  simp only [same, Bool.and_eq_true, beq_iff_eq] at h
  funext i
  fin_cases i
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

def Index.entries : Index → List Cut
  | leaf xs => xs
  | node _ lo hi => lo.entries ++ hi.entries

theorem Index.mem_entries {idx : Index} {k : ℕ} (hx : x ∈ idx.get k) :
    x ∈ idx.entries := by
  induction idx with
  | leaf => exact hx
  | node p lo hi ih₁ ih₂ =>
    rw [entries, List.mem_append]
    rw [get] at hx
    split at hx
    · exact Or.inl (ih₁ hx)
    · exact Or.inr (ih₂ hx)

def Index.contains (idx : Index) (f : Cut → ℕ) (a : Cut) : Bool :=
  (idx.get (f a)).any fun b => a.1 == b.1 && same a.2 b.2

theorem Index.mem_get {idx : Index} {f : Cut → ℕ}
    (h : idx.contains f x = true) : x ∈ idx.get (f x) := by
  obtain ⟨b, hb, eq⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true] at eq
  have ee : x = b := Prod.ext (beq_iff_eq.mp eq.1) (eq_of_same eq.2)
  rwa [← ee] at hb

def adjust (m : ℕ) (x : Cut) (a : Bool) : Vec :=
  x.2 - if a then (fun c => (m : ℤ) * mass [x.1] c) else 0

def test (m : ℕ) (x y z : Cut) : Bool :=
  [false, true].any fun a => [false, true].any fun b => [false, true].any fun c =>
    same (adjust m x a + adjust m z c) (adjust m y b + adjust m y b)

theorem test_sound (hs : s.m = m) (h : test m x y z = true) : rounds s x y z := by
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp h
  obtain ⟨b, _, hb⟩ := List.any_eq_true.mp ha
  obtain ⟨c, _, hc⟩ := List.any_eq_true.mp hb
  refine ⟨a, b, c, ?_⟩
  unfold change Scale.scale
  rw [hs]
  exact eq_of_same hc

def row (m a b : ℕ) (Y Z : Index) (x : Cut) (rs : List ℕ) : Bool :=
  (intersect m a b (key m x) == mask rs) &&
  rs.all fun r => (Y.get ((key m x + r) % m)).all fun y =>
    (Z.get r).all fun z => test m x y z

def rows (m a b : ℕ) (Y Z : Index) : List Cut → List (List ℕ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, rs :: rest => row m a b Y Z x rs && rows m a b Y Z xs rest

theorem has_row {a b : ℕ} {Y Z : Index} {xs : List Cut} {cert : List (List ℕ)}
    (h : rows m a b Y Z xs cert = true) (hx : x ∈ xs) :
    ∃ rs, row m a b Y Z x rs = true := by
  induction xs generalizing cert with
  | nil => simp at hx
  | cons u xs ih =>
    cases cert with
    | nil => simp [rows] at h
    | cons rs rest =>
      rw [rows, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨rs, h.1⟩
      exact ih h.2 hx

def verify (m : ℕ) (X Y Z : Index) (cert : List (List ℕ)) : Bool :=
  rows m (mask (Y.entries.map (twice m))) (mask (Z.entries.map (key m))) Y Z X.entries cert

theorem sound {X Y Z : Index} {cert : List (List ℕ)} (hs : s.m = m)
    (h : verify m X Y Z cert = true) :
    ∀ x y z, X.contains (key m) x = true → Y.contains (twice m) y = true →
      Z.contains (key m) z = true → compatible s x y z → rounds s x y z := by
  intro x y z hx hy hz hc
  have hm : 0 < m := by have := s.positive; omega
  obtain ⟨rs, hr⟩ := has_row h (Index.mem_entries (Index.mem_get hx))
  rw [row, Bool.and_eq_true, beq_iff_eq] at hr
  have ha := (bit_mask _ _).mpr (List.mem_map_of_mem (f := twice m)
    (Index.mem_entries (Index.mem_get hy)))
  have hb := (bit_mask _ _).mpr (List.mem_map_of_mem (f := key m)
    (Index.mem_entries (Index.mem_get hz)))
  have e := compatible_key hs hc
  rw [e] at ha
  have bit := bit_intersect (key_lt hm x) (key_lt hm z) ha hb
  rw [hr.1, bit_mask] at bit
  have r := List.all_eq_true.mp hr.2 _ bit
  rw [← e] at r
  have q := List.all_eq_true.mp r _ (Index.mem_get hy)
  exact test_sound hs (List.all_eq_true.mp q _ (Index.mem_get hz))

end ProofLab.Abelian.RoundCheck
