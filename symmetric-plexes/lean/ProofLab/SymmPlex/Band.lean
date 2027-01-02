import ProofLab.SymmPlex.Basic

/-!
# The band

Proposition 5 of the paper. In `K × ZMod n`, with `n ≥ 3` odd, the cells with difference 0 and those
with difference `±1` and `b = g a` form the band, which is partitioned into `r` plexes. The other
cells get transversal colours. A cell is coloured according to its slot `t`, the second coordinate
of its symbol, and the conditions involve only three consecutive slots.
-/

namespace ProofLab.SymmPlex

open Finset

/-- The number of the table used in slot `j`: `0 1 2 3 4 3 4 …`. -/
def wd (j : ℕ) : Fin 5 :=
  if j = 0 then 0 else if j = 1 then 1 else if j = 2 then 2 else if j % 2 = 1 then 3 else 4

/-- The triples of table numbers that occur in three consecutive slots. -/
def tr : List (Fin 5 × Fin 5 × Fin 5) :=
  [(4, 0, 1), (2, 0, 1), (0, 1, 2), (1, 2, 0), (1, 2, 3), (2, 3, 4), (3, 4, 3), (4, 3, 4), (3, 4, 0)]

/-- A finite certificate. `D s a b` colours the diagonal block and `B s a` the link cell `(a, g a)`.
The fields `row` and `sym` are conditions (1) and (2) of the paper. -/
structure Cert (K : Type) [AddCommGroup K] [Fintype K] [DecidableEq K] (r : ℕ) where
  g : K → K
  g_bij : Function.Bijective g
  g_cm : Function.Bijective fun x => x + g x
  D : Fin 5 → K → K → Fin r
  B : Fin 5 → K → Fin r
  symm : ∀ s a b, D s a b = D s b a
  row : ∀ p ∈ tr, ∀ i a, (univ.filter fun b => D p.2.1 a b = i).card +
    (univ.filter fun b => b = g a ∧ B p.2.2 a = i).card +
    (univ.filter fun b => a = g b ∧ B p.1 b = i).card = 2
  sym : ∀ s i e, (univ.filter fun a => D s a (e - a) = i).card +
    (univ.filter fun a => e - a = g a ∧ B s a = i).card +
    (univ.filter fun a => a = g (e - a) ∧ B s (e - a) = i).card = 2

section
variable {n : ℕ} [NeZero n]

/-- The table used in the slot `t : ZMod n`. -/
def W (t : ZMod n) : Fin 5 := wd t.val

theorem val_succ (t : ZMod n) : (t + 1).val = if t.val + 1 = n then 0 else t.val + 1 := by
  have h := ZMod.val_lt t
  split_ifs with h1
  · have h3 : t + 1 = ((t.val + 1 : ℕ) : ZMod n) := by simp
    rw [h3, h1]; simp
  · have h3 : t + 1 = ((t.val + 1 : ℕ) : ZMod n) := by simp
    rw [h3, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem W_tr (hn : n % 2 = 1) (h3 : 3 ≤ n) (t : ZMod n) : (W (t - 1), W t, W (t + 1)) ∈ tr := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by simp⟩
  rw [add_sub_cancel_right]
  have h1 := val_succ u
  have h2 := val_succ (u + 1)
  have h0 := ZMod.val_lt u
  unfold W
  rw [h2, h1]
  generalize u.val = j at *
  clear h1 h2
  by_cases c1 : j + 1 = n
  · rw [ite_eq_left c1, ite_eq_right (by omega)]
    rcases Nat.lt_or_ge j 3 with h | h
    · have : j = 2 := by omega
      subst this; decide
    · have : wd j = 4 := by unfold wd; rw [ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right] <;> omega
      rw [this]; decide
  · rw [ite_eq_right c1]
    by_cases c2 : j + 1 + 1 = n
    · rw [ite_eq_left c2]
      rcases Nat.lt_or_ge j 3 with h | h
      · have : j = 1 := by omega
        subst this; decide
      · have e1 : wd j = 3 := by unfold wd; rw [ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_left] <;> omega
        have e2 : wd (j + 1) = 4 := by unfold wd; rw [ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right] <;> omega
        rw [e1, e2]; decide
    · rw [ite_eq_right c2]
      rcases Nat.lt_or_ge j 3 with h | h
      · interval_cases j <;> decide
      · rcases Nat.mod_two_eq_zero_or_one j with hj | hj
        · have e0 : wd j = 4 := by unfold wd; rw [ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right] <;> omega
          have e1 : wd (j + 1) = 3 := by unfold wd; rw [ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_left] <;> omega
          have e2 : wd (j + 1 + 1) = 4 := by
            unfold wd; rw [ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right] <;> omega
          rw [e0, e1, e2]; decide
        · have e0 : wd j = 3 := by unfold wd; rw [ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_left] <;> omega
          have e1 : wd (j + 1) = 4 := by unfold wd; rw [ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_right] <;> omega
          have e2 : wd (j + 1 + 1) = 3 := by
            unfold wd; rw [ite_eq_right, ite_eq_right, ite_eq_right, ite_eq_left] <;> omega
          rw [e0, e1, e2]; decide

/-- The chosen half of the nonzero elements of `ZMod n`. It contains `1`. -/
def zpos (d : ZMod n) : Prop := d.val < (-d).val

instance : DecidablePred (zpos (n := n)) := fun _ => inferInstanceAs (Decidable (_ < _))

theorem two_bij (hn : n % 2 = 1) : Function.Bijective fun a : ZMod n => a + a := by
  have hc : IsUnit (2 : ZMod n) := by
    have : IsUnit ((2 : ℕ) : ZMod n) := by
      rw [ZMod.isUnit_iff_coprime]
      exact (Nat.coprime_two_left.2 (Nat.odd_iff.2 hn))
    simpa using this
  obtain ⟨w, hw⟩ := hc.exists_right_inv
  have e1 : ∀ c, w * (c + c) = c := fun c => by
    rw [show w * (c + c) = 2 * w * c by ring, hw, one_mul]
  refine ⟨fun a b h => ?_, fun b => ⟨w * b, ?_⟩⟩
  · have h1 : w * (a + a) = w * (b + b) := congrArg (w * ·) h
    rwa [e1, e1] at h1
  · exact (mul_add w b b).symm.trans (e1 b)

theorem zpos_half (hn : n % 2 = 1) : Half (zpos (n := n)) := by
  intro d h0
  have hne : d.val ≠ (-d).val := by
    intro h
    have h1 : d = -d := ZMod.val_injective n h
    apply h0
    apply (two_bij hn).1
    simp only [add_zero]
    nth_rw 2 [h1]
    simp
  unfold zpos
  rw [neg_neg]
  omega

theorem zpos_one (h3 : 3 ≤ n) : zpos (1 : ZMod n) := by
  have : Fact (1 < n) := ⟨by omega⟩
  unfold zpos
  rw [ZMod.neg_val, ite_eq_right one_ne_zero, ZMod.val_one]
  omega

end

variable {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K] {r : ℕ}

theorem Cert.sp (C : Cert K r) (n : ℕ) [NeZero n] (hn : n % 2 = 1) (h3 : 3 ≤ n) :
    SP (K × ZMod n) := by
  classical
  have : Fact (1 < n) := ⟨by omega⟩
  have hp := zpos_half (n := n) hn
  have h2 := two_bij (n := n) hn
  have h1p := zpos_one (n := n) h3
  have h10 : (1 : ZMod n) ≠ 0 := one_ne_zero
  have h11 : (1 : ZMod n) ≠ -1 := pos_ne_neg hp h10
  let low : K × ZMod n → K × ZMod n → K := fun x y => if zpos (y.2 - x.2) then x.1 else y.1
  let col : K × ZMod n → K × ZMod n → Fin r ⊕ (ZMod n × K) := fun x y =>
    if x.2 = y.2 then Sum.inl (C.D (W (x.2 + y.2)) x.1 y.1)
    else if T C.g zpos x y = (1, 0) then Sum.inl (C.B (W (x.2 + y.2)) (low x y))
    else Sum.inr (T C.g zpos x y)
  have lowsymm : ∀ x y : K × ZMod n, x.2 ≠ y.2 → low x y = low y x := by
    intro x y h
    have h4 := hp (y.2 - x.2) (sub_ne_zero.2 h.symm)
    rw [neg_sub] at h4
    by_cases h5 : zpos (y.2 - x.2)
    · simp [low, h5, h4.1 h5]
    · have h6 : zpos (x.2 - y.2) := not_not.1 fun h6 => h5 (h4.2 h6)
      simp [low, h5, h6]
  have n1 : ∀ u : ZMod n, u ≠ u + 1 := fun u h => h10 (by simpa using h.symm)
  have n2 : ∀ u : ZMod n, u ≠ u - 1 := fun u h => h10 (by simpa using h.symm)
  have n3 : ∀ u : ZMod n, u + 1 ≠ u - 1 := by
    intro u h
    rw [sub_eq_add_neg] at h
    exact h11 (add_left_cancel h)
  have cD : ∀ (a b : K) (u : ZMod n) i, col (a, u) (b, u) = Sum.inl i ↔ C.D (W (u + u)) a b = i := by
    intro a b u i; simp [col]
  have cU : ∀ (a b : K) (u v : ZMod n) i, v = u + 1 →
      (col (a, u) (b, v) = Sum.inl i ↔ b = C.g a ∧ C.B (W (u + v)) a = i) := by
    rintro a b u v i rfl
    have hT := T_eq_iff (θ := C.g) hp (x := (a, u)) (y := (b, u + 1)) (n1 u) (d := 1) (c := 0) h1p
    have hl : low (a, u) (b, u + 1) = a := by simp [low, h1p]
    have hT' : T C.g zpos (a, u) (b, u + 1) = (1, 0) ↔ b = C.g a := by
      rw [hT]
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩)
        · simpa using h
        · exfalso
          simp only at h
          apply h11
          have : u + (1 + 1) = u + 0 := by rw [add_zero]; nth_rw 2 [h]; abel
          exact eq_neg_of_add_eq_zero_left (add_left_cancel this)
      · rintro rfl; left; simp
    by_cases h : b = C.g a
    · have h4 := hT'.2 h
      simp only [col, ite_eq_right (n1 u), ite_eq_left h4, hl, Sum.inl.injEq]
      simp [h]
    · have h4 : ¬ T C.g zpos (a, u) (b, u + 1) = (1, 0) := fun h5 => h (hT'.1 h5)
      simp only [col, ite_eq_right (n1 u), ite_eq_right h4]
      simp [h]
  have csymm : ∀ x y, col x y = col y x := by
    intro x y
    by_cases h : x.2 = y.2
    · simp [col, h, C.symm _ x.1 y.1]
    · simp only [col, ite_eq_right h, ite_eq_right (Ne.symm h)]
      rw [T_symm hp h, lowsymm x y h, add_comm x.2 y.2]
  have cL : ∀ (a b : K) (u v : ZMod n) i, v = u - 1 →
      (col (a, u) (b, v) = Sum.inl i ↔ a = C.g b ∧ C.B (W (u + v)) b = i) := by
    intro a b u v i h
    rw [csymm, cU b a v u i (by rw [h]; simp), add_comm v u]
  have c0 : ∀ (a b : K) (u v : ZMod n) i, v ≠ u → v ≠ u + 1 → v ≠ u - 1 →
      col (a, u) (b, v) ≠ Sum.inl i := by
    intro a b u v i k1 k2 k3 h
    have h5 : ¬ T C.g zpos (a, u) (b, v) = (1, 0) := by
      intro h6
      rcases (T_eq_iff (θ := C.g) hp (x := (a, u)) (y := (b, v)) (Ne.symm k1) h1p).1 h6 with
        ⟨h7, _⟩ | ⟨h7, _⟩
      · exact k2 h7
      · exact k3 (by simp only at h7; rw [h7]; simp)
    simp only [col, ite_eq_right (Ne.symm k1), ite_eq_right h5] at h
    exact absurd h (by simp)
  have cR : ∀ x y p, p ≠ ((1 : ZMod n), (0 : K)) →
      (col x y = Sum.inr p ↔ x.2 ≠ y.2 ∧ T C.g zpos x y = p) := by
    intro x y p h
    by_cases h4 : x.2 = y.2
    · simp [col, h4]
    · by_cases h5 : T C.g zpos x y = (1, 0)
      · simp only [col, ite_eq_right h4, ite_eq_left h5]
        simp [h5, Ne.symm h]
      · simp [col, ite_eq_right h4, ite_eq_right h5, h4]
  refine SP.of_valid (fun k => k.elim (fun _ => True) fun p => (zpos p.1 ∧ p.1 ≠ 0) ∧ p ≠ (1, 0))
    col ?_ csymm ?_ ?_
  · intro x y
    by_cases h : x.2 = y.2
    · simp [col, h]
    · by_cases h5 : T C.g zpos x y = (1, 0)
      · simp [col, h, h5]
      · simp only [col, ite_eq_right h, ite_eq_right h5, Sum.elim_inr]
        refine ⟨⟨T_pos hp h, ?_⟩, h5⟩
        unfold T
        split_ifs
        · exact sub_ne_zero.2 (Ne.symm h)
        · exact sub_ne_zero.2 h
  · rintro (i | p) hk ⟨a, u⟩
    · have hs : (univ.filter fun y : K × ZMod n => col (a, u) y = Sum.inl i).card =
          ∑ v : ZMod n, (univ.filter fun b : K => col (a, u) (b, v) = Sum.inl i).card := by
        simp only [card_filter]
        rw [Fintype.sum_prod_type_right]
      rw [hs, ← sum_subset (subset_univ {u, u + 1, u - 1})]
      · rw [sum_insert, sum_insert, sum_singleton]
        · have h4 := C.row _ (W_tr hn h3 (u + u)) i a
          simp only at h4
          rw [← h4]
          simp only [cD, cU a _ u (u + 1) i rfl, cL a _ u (u - 1) i rfl]
          rw [← add_assoc, ← add_sub_assoc]
          ring
        · simpa using n3 u
        · simp only [mem_insert, mem_singleton, not_or]; exact ⟨n1 u, n2 u⟩
      · intro v _ hv
        simp only [mem_insert, mem_singleton, not_or] at hv
        rw [card_eq_zero, filter_eq_empty_iff]
        intro b _
        exact c0 a b u v i hv.1 hv.2.1 hv.2.2
    · obtain ⟨d, e⟩ := p
      rw [← T_row C.g_bij hp hk.1.1 hk.1.2 e (a, u)]
      congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and]
      exact cR _ _ _ hk.2
  · rintro (i | p) hk ⟨e, t⟩
    · have hs : (univ.filter fun x : K × ZMod n => col x ((e, t) - x) = Sum.inl i).card =
          ∑ u : ZMod n, (univ.filter fun a : K => col (a, u) (e - a, t - u) = Sum.inl i).card := by
        simp only [card_filter]
        rw [Fintype.sum_prod_type_right]
        rfl
      obtain ⟨u0, hu0⟩ := h2.2 t
      obtain ⟨u1, hu1⟩ := h2.2 (t - 1)
      obtain ⟨u2, hu2⟩ := h2.2 (t + 1)
      simp only at hu0 hu1 hu2
      have e0 : t - u0 = u0 := by rw [← hu0]; abel
      have e1 : t - u1 = u1 + 1 := by rw [sub_eq_iff_eq_add.1 hu1.symm]; abel
      have e2 : t - u2 = u2 - 1 := by rw [eq_sub_iff_add_eq.2 hu2.symm]; abel
      have q : ∀ u, t - u = u → u = u0 := fun u h => h2.1 (by
        simp only; rw [hu0]; nth_rw 1 [← h]; abel)
      have q1 : ∀ u, t - u = u + 1 → u = u1 := fun u h => h2.1 (by
        simp only; rw [hu1, sub_eq_iff_eq_add.1 h]; abel)
      have q2 : ∀ u, t - u = u - 1 → u = u2 := fun u h => h2.1 (by
        simp only; rw [hu2, sub_eq_iff_eq_add.1 h]; abel)
      have d01 : u0 ≠ u1 := by
        rintro rfl; exact n1 _ (e0.symm.trans e1)
      have d02 : u0 ≠ u2 := by
        rintro rfl; exact n2 _ (e0.symm.trans e2)
      have d12 : u1 ≠ u2 := by
        rintro rfl; exact n3 _ (e1.symm.trans e2)
      rw [hs, ← sum_subset (subset_univ {u0, u1, u2})]
      · rw [sum_insert, sum_insert, sum_singleton]
        · rw [← C.sym (W t) i e]
          have s1 : ∀ u : ZMod n, u + (t - u) = t := fun u => by abel
          simp only [cU _ _ u1 (t - u1) i e1, cL _ _ u2 (t - u2) i e2, s1]
          rw [e0]
          simp only [cD, hu0]
          ring
        · simpa using d12
        · simp only [mem_insert, mem_singleton, not_or]; exact ⟨d01, d02⟩
      · intro u _ hu
        simp only [mem_insert, mem_singleton, not_or] at hu
        rw [card_eq_zero, filter_eq_empty_iff]
        intro b _
        exact c0 _ _ u _ i (fun h => hu.1 (q u h)) (fun h => hu.2.1 (q1 u h))
          (fun h => hu.2.2 (q2 u h))
    · obtain ⟨d, c⟩ := p
      rw [← T_sym C.g_cm hp h2 hk.1.1 hk.1.2 c (e, t)]
      congr 1
      ext y
      simp only [mem_filter, mem_univ, true_and]
      exact cR _ _ _ hk.2

end ProofLab.SymmPlex
