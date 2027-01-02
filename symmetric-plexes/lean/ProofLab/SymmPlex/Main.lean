import ProofLab.SymmPlex.Defs
import ProofLab.SymmPlex.Tables
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Symmetric 2-plex partitions when the Sylow 2-subgroup is elementary abelian

This proves the case of Conjecture 2 of Cavenagh and Wanless (arXiv:2612.50637) in which the Sylow
2-subgroup is elementary abelian of order at least 4 and the group is not itself a 2-group.
-/

namespace ProofLab.SymmPlex

open Finset

theorem two_smul_zmod : ∀ y : ZMod 2, 2 • y = 0 := by decide

/-- Elementary abelian 2-groups of the same order are isomorphic. -/
theorem elem_equiv {E F : Type} [AddCommGroup E] [Finite E] [AddCommGroup F] [Finite F]
    (hE : ∀ x : E, 2 • x = 0) (hF : ∀ x : F, 2 • x = 0) (h : Nat.card E = Nat.card F) :
    Nonempty (E ≃+ F) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ := AddCommGroup.zmodModule hE
  let _ := AddCommGroup.zmodModule hF
  have h1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E)
  have h2 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F)
  rw [h, h2, Nat.card_zmod] at h1
  have h3 := Nat.pow_right_injective (le_refl 2) h1
  exact ⟨(LinearEquiv.ofFinrankEq E F h3.symm).toAddEquiv⟩

theorem cm_odd {A : Type} [AddCommGroup A] (h2 : Function.Bijective fun a : A => a + a) :
    CM A := ⟨id, Function.bijective_id, h2⟩

/-- `Z₂^m × ZMod n` for `m ≥ 2` and odd `n ≥ 3`, together with a complete mapping of `Z₂^m`. -/
theorem base (n : ℕ) [NeZero n] (hn : n % 2 = 1) (h3 : 3 ≤ n) (m : ℕ) (hm : 2 ≤ m) :
    SP ((Fin m → ZMod 2) × ZMod n) ∧ CM (Fin m → ZMod 2) := by
  have hE : ∀ (m : ℕ) (x : Fin m → ZMod 2), 2 • x = 0 := by
    exact fun m x => funext fun i => two_smul_zmod (x i)
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 4 with h | h
    · obtain rfl | rfl : m = 2 ∨ m = 3 := by omega
      · obtain ⟨e⟩ := elem_equiv (E := Q) (F := Fin 2 → ZMod 2) (by decide) (hE 2) (by simp)
        exact ⟨(cert2.sp n hn h3).congr (e.prodCongr (AddEquiv.refl _)), cm_Q.congr e⟩
      · obtain ⟨e⟩ := elem_equiv (E := Q3) (F := Fin 3 → ZMod 2) (by decide) (hE 3) (by simp)
        exact ⟨(cert3.sp n hn h3).congr (e.prodCongr (AddEquiv.refl _)), cm_Q3.congr e⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      obtain ⟨i1, i2⟩ := ih k (by omega) (by omega)
      obtain ⟨e⟩ := elem_equiv (E := (Fin k → ZMod 2) × Q) (F := Fin (k + 2) → ZMod 2)
        (by rintro ⟨x, y⟩
            exact Prod.ext (hE k x) ((by decide : ∀ y : Q, 2 • y = 0) y))
        (hE _) (by simp [pow_succ]; ring)
      refine ⟨?_, (i2.prod cm_Q).congr e⟩
      have := i1.klein (i2.prod (cm_odd (two_bij hn)))
      refine this.congr ((?_ : ((Fin k → ZMod 2) × ZMod n) × Q ≃+
        ((Fin k → ZMod 2) × Q) × ZMod n).trans (e.prodCongr (AddEquiv.refl _)))
      exact
        { toFun := fun x => ((x.1.1, x.2), x.1.2)
          invFun := fun x => ((x.1.1, x.2), x.1.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl }

/-- A nontrivial abelian group of odd order has a direct factor `ZMod n` with `n ≥ 3` odd. -/
theorem odd_split (A : Type) [AddCommGroup A] [Finite A] (ho : Nat.card A % 2 = 1)
    (h1 : Nontrivial A) : ∃ (n : ℕ) (R : Type) (_ : AddCommGroup R) (_ : Finite R),
      n % 2 = 1 ∧ 3 ≤ n ∧ Nat.card R % 2 = 1 ∧ Nonempty (A ≃+ ZMod n × R) := by
  classical
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  let e' : A ≃+ ∀ i, ZMod (n i) := e.trans (DirectSum.addEquivProd _)
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : Subsingleton A := e'.toEquiv.subsingleton
    exact not_subsingleton A this
  obtain ⟨i⟩ := hne
  have : ∀ j, NeZero (n j) := fun j => ⟨by have := hn j; omega⟩
  let f : (∀ j, ZMod (n j)) ≃+ ZMod (n i) × (∀ j : {j // j ≠ i}, ZMod (n j)) :=
    { Equiv.piSplitAt i (fun j => ZMod (n j)) with map_add' := fun _ _ => rfl }
  have hc : Nat.card A = n i * Nat.card (∀ j : {j // j ≠ i}, ZMod (n j)) := by
    rw [Nat.card_congr (e'.trans f).toEquiv, Nat.card_prod, Nat.card_zmod]
  rw [hc, Nat.mul_mod] at ho
  have a1 : n i % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (n i) with h | h
    · simp [h] at ho
    · exact h
  refine ⟨n i, _, inferInstance, inferInstance, a1, by have := hn i; omega, ?_, ⟨e'.trans f⟩⟩
  rw [a1] at ho; simpa using ho

theorem bij_of_odd (A : Type) [AddCommGroup A] [Finite A] (ho : Nat.card A % 2 = 1) :
    Function.Bijective fun a : A => a + a := by
  have h : Function.Injective fun a : A => a + a := by
    intro a b hab
    simp only at hab
    have h1 : 2 • (a - b) = 0 := by rw [two_nsmul]; rw [← sub_eq_zero.2 hab]; abel
    have h2 : Nat.card A • (a - b) = 0 := card_nsmul_eq_zero'
    have h3 : a - b = 0 := by
      have : (2 * (Nat.card A / 2) + 1) • (a - b) = 0 := by
        rw [show 2 * (Nat.card A / 2) + 1 = Nat.card A by omega]; exact h2
      rw [add_nsmul, mul_comm, mul_nsmul, one_nsmul, ← mul_nsmul, mul_comm, mul_nsmul, h1] at this
      simpa using this
    exact sub_eq_zero.1 h3
  exact Finite.injective_iff_bijective.1 h

/-- The main theorem, stated for colourings. -/
theorem sp_main (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h4 : 4 ∣ Fintype.card G) (h2 : ∀ x : G, 4 • x = 0 → 2 • x = 0)
    (hne : ∃ x : G, 2 • x ≠ 0) : SP G := by
  classical
  -- Write the order as 2^a * b with b odd and split G by multiplication by b
  obtain ⟨a, b, hb, hab⟩ := Nat.exists_eq_two_pow_mul_odd (n := Fintype.card G)
    Fintype.card_ne_zero
  have hpow : ∀ (k : ℕ) (x : G), 2 ^ k • x = 0 → 2 • x = 0 := by
    intro k
    induction k with
    | zero => intro x hx; simp only [pow_zero, one_nsmul] at hx; simp [hx]
    | succ k ih =>
      intro x hx
      apply h2
      have : 2 • (2 • x) = 0 := ih (2 • x) (by rw [← mul_nsmul', ← pow_succ]; exact hx)
      rw [← mul_nsmul'] at this
      exact this
  have h2b : ∀ x : G, 2 • (b • x) = 0 := by
    intro x
    apply hpow a
    rw [← mul_nsmul', ← hab]
    exact card_nsmul_eq_zero
  obtain ⟨c, hc⟩ := hb
  let E : AddSubgroup G := (nsmulAddMonoidHom (α := G) 2).ker
  let A : AddSubgroup G := (nsmulAddMonoidHom (α := G) b).ker
  have mE : ∀ x, x ∈ E ↔ 2 • x = 0 := fun x => Iff.rfl
  have mA : ∀ x, x ∈ A ↔ b • x = 0 := fun x => Iff.rfl
  have hEb : ∀ x : G, 2 • x = 0 → b • x = x := by
    intro x hx
    rw [hc, add_nsmul, mul_nsmul, hx]; simp
  let φ : G ≃+ E × A :=
    { toFun := fun x => (⟨b • x, h2b x⟩, ⟨x - b • x, by
        rw [mA, nsmul_sub, hEb _ (h2b x), sub_self]⟩)
      invFun := fun p => p.1.1 + p.2.1
      left_inv := fun x => by simp
      right_inv := by
        rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        have h5 : b • (x + y) = x := by rw [nsmul_add, hEb x hx, (mA y).1 hy, add_zero]
        refine Prod.ext (Subtype.ext h5) (Subtype.ext ?_)
        simp only [h5]; abel
      map_add' := fun x y => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · simp
        · simp only [nsmul_add, Prod.snd_add, AddSubgroup.coe_add]; abel }
  have hE2 : ∀ x : E, 2 • x = 0 := fun x => Subtype.ext x.2
  have hAodd : Nat.card A % 2 = 1 := by
    by_contra h
    have h5 : 2 ∣ Nat.card A := by omega
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := A) 2 h5
    have h6 : 2 • x = 0 := by rw [← hx]; exact addOrderOf_nsmul_eq_zero x
    have h7 : x = 0 := by
      apply Subtype.ext
      have h8 : 2 • (x : G) = 0 := by simpa using congrArg Subtype.val h6
      rw [← hEb _ h8]; exact (mA _).1 x.2
    rw [h7, addOrderOf_zero] at hx
    exact absurd hx (by decide)
  have hAn : Nontrivial A := by
    obtain ⟨x, hx⟩ := hne
    refine ⟨⟨⟨x - b • x, by rw [mA, nsmul_sub, hEb _ (h2b x), sub_self]⟩, 0, ?_⟩⟩
    intro h
    have h5 : x - b • x = 0 := congrArg Subtype.val h
    exact hx (by rw [sub_eq_zero.1 h5]; exact h2b x)
  -- E has order 2^m with m ≥ 2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.card E = 2 ^ m := by
    let _ := AddCommGroup.zmodModule hE2
    exact ⟨_, by rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E), Nat.card_zmod]⟩
  have hm2 : 2 ≤ m := by
    have h5 : 4 ∣ 2 ^ m * Nat.card A := by
      rw [← hm, ← Nat.card_prod, ← Nat.card_congr φ.toEquiv, Nat.card_eq_fintype_card]; exact h4
    have h6 : Nat.Coprime 4 (Nat.card A) := by
      rw [show 4 = 2 ^ 2 by rfl]
      exact Nat.Coprime.pow_left 2 (Nat.coprime_two_left.2 (Nat.odd_iff.2 hAodd))
    have h7 : 2 ^ 2 ∣ 2 ^ m := by simpa using h6.dvd_of_dvd_mul_right h5
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 h7
  obtain ⟨e⟩ := elem_equiv (E := Fin m → ZMod 2) (F := E)
    (fun x => funext fun i => two_smul_zmod (x i)) hE2
    (by rw [hm]; simp)
  obtain ⟨n, R, iR, fR, hn, hn3, hR, ⟨f⟩⟩ := odd_split A hAodd hAn
  have : NeZero n := ⟨by omega⟩
  have := Fintype.ofFinite R
  obtain ⟨s1, s2⟩ := base n hn hn3 m hm2
  have s3 := s1.odd (A := R) (s2.prod (cm_odd (two_bij hn))) (bij_of_odd R hR)
  refine s3.congr ?_
  refine AddEquiv.trans ?_ φ.symm
  refine AddEquiv.trans ?_ (e.prodCongr f.symm)
  exact AddEquiv.prodAssoc

theorem SP.partition {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (h : SP G) :
    ∃ F : Finpartition (univ : Finset (G × G)), ∀ P ∈ F.parts, IsSymmTwoPlex P := by
  classical
  obtain ⟨κ, _, _, c, hs, hr, ht⟩ := h
  let cl : κ → Finset (G × G) := fun k => univ.filter fun p => c p.1 p.2 = k
  have hne : ∀ k, (cl k).Nonempty := by
    intro k
    have h1 : (univ.filter fun y => c 0 y = k).Nonempty := by
      rw [← card_pos, hr k 0]; norm_num
    obtain ⟨y, hy⟩ := h1
    exact ⟨(0, y), by simpa [cl] using hy⟩
  refine ⟨⟨univ.image cl, ?_, ?_, ?_⟩, ?_⟩
  · rw [supIndep_iff_pairwiseDisjoint]
    intro P hP R hR hPR
    simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hP hR
    obtain ⟨k, rfl⟩ := hP
    obtain ⟨l, rfl⟩ := hR
    simp only [Function.onFun, id, disjoint_left, cl, mem_filter, mem_univ, true_and]
    intro p h1 h2
    exact hPR (by rw [← h1, ← h2])
  · ext p
    simp only [mem_sup, mem_image, mem_univ, true_and, id, iff_true]
    exact ⟨_, ⟨c p.1 p.2, rfl⟩, by simp [cl]⟩
  · simp only [bot_eq_empty, mem_image, mem_univ, true_and, not_exists]
    intro k hk
    exact (hne k).ne_empty hk
  · intro P hP
    simp only [mem_image, mem_univ, true_and] at hP
    obtain ⟨k, rfl⟩ := hP
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y h
      simp only [cl, mem_filter, mem_univ, true_and] at h ⊢
      rw [hs]; exact h
    · intro x
      rw [← hr k x]
      refine card_bij (fun p _ => p.2) ?_ ?_ ?_
      · rintro ⟨a, b⟩ h; simp only [cl, mem_filter, mem_univ, true_and] at h ⊢
        rw [← h.2]; exact h.1
      · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' e1
        simp only [cl, mem_filter, mem_univ, true_and] at h h' e1
        rw [h.2, h'.2, e1]
      · intro b h
        exact ⟨(x, b), by simpa [cl] using h, rfl⟩
    · intro y
      rw [← hr k y]
      refine card_bij (fun p _ => p.1) ?_ ?_ ?_
      · rintro ⟨a, b⟩ h; simp only [cl, mem_filter, mem_univ, true_and] at h ⊢
        rw [← h.2, hs]; exact h.1
      · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' e1
        simp only [cl, mem_filter, mem_univ, true_and] at h h' e1
        rw [h.2, h'.2, e1]
      · intro b h
        refine ⟨(b, y), ?_, rfl⟩
        simp only [cl, mem_filter, mem_univ, true_and] at h ⊢
        rw [hs]; exact ⟨h, trivial⟩
    · intro s
      rw [← ht k s]
      refine card_bij (fun p _ => p.1) ?_ ?_ ?_
      · rintro ⟨a, b⟩ h; simp only [cl, mem_filter, mem_univ, true_and] at h ⊢
        rw [← h.2, add_sub_cancel_left]; exact h.1
      · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' e1
        simp only [cl, mem_filter, mem_univ, true_and] at h h' e1
        subst e1
        exact Prod.ext rfl (add_left_cancel (h.2.trans h'.2.symm))
      · intro b h
        refine ⟨(b, s - b), ?_, rfl⟩
        simp only [cl, mem_filter, mem_univ, true_and] at h ⊢
        exact ⟨h, by abel⟩

/-- **Theorem 1.** If 4 divides the order of `G`, the Sylow 2-subgroup is elementary abelian and `G`
is not a 2-group, then the addition table has a partition into symmetric 2-plexes. -/
theorem main (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h4 : 4 ∣ Fintype.card G) (h2 : ∀ x : G, 4 • x = 0 → 2 • x = 0)
    (hne : ∃ x : G, 2 • x ≠ 0) :
    ∃ F : Finpartition (univ : Finset (G × G)), ∀ P ∈ F.parts, IsSymmTwoPlex P :=
  (sp_main G h4 h2 hne).partition

end ProofLab.SymmPlex
