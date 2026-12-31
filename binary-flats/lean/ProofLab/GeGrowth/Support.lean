import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Finset.Card

/-!
# Support sizes of independent-flat-free families

Bounded gaps from the multiset condition of Stone, *A sharp exponential
flat-growth barrier*, §4. These are statements about sizes. They do not
assert that every such size spectrum can be realized by a matroid.
-/

namespace ProofLab.GeGrowth

/-- A list of `m` support sizes, with repetitions allowed, contains a
subcollection of at least two terms whose sum is itself a support size. -/
def FiniteSumsProperty (S : Set ℕ) (m : ℕ) : Prop :=
  ∀ a : Multiset ℕ, a.card = m → (∀ x ∈ a, x ∈ S) →
    ∃ b ≤ a, 2 ≤ b.card ∧ b.sum ∈ S

/-- Every size admits a strictly larger size within a fixed distance.
If no distance works, one can grow a multiset of any length avoiding all
nontrivial sums by choosing the next gap wider than the current sum. -/
theorem finiteSums_boundedGaps {S : Set ℕ} {m : ℕ}
    (hpos : ∀ k ∈ S, 0 < k) (hs : FiniteSumsProperty S m) :
    ∃ D : ℕ, ∀ t ∈ S, ∃ u ∈ S, t < u ∧ u ≤ t + D := by
  classical
  by_contra h
  have aux (k : ℕ) : ∃ a : Multiset ℕ, a.card = k ∧ (∀ x ∈ a, x ∈ S) ∧
      ∀ b ≤ a, 2 ≤ b.card → b.sum ∉ S := by
    induction k with
    | zero =>
        refine ⟨0, rfl, by simp, fun b hb hb' => ?_⟩
        have := Multiset.card_le_card hb
        rw [Multiset.card_zero] at this
        omega
    | succ k ih =>
        obtain ⟨a, ha, hmem, havoid⟩ := ih
        have gap : ∃ t ∈ S, ¬∃ u ∈ S, t < u ∧ u ≤ t + a.sum := by
          by_contra h'
          exact h ⟨a.sum, fun t ht => Classical.byContradiction fun h'' => h' ⟨t, ht, h''⟩⟩
        obtain ⟨t, ht, ht'⟩ := gap
        refine ⟨t ::ₘ a, by simp [ha], ?_, ?_⟩
        · intro x hx
          rcases Multiset.mem_cons.mp hx with rfl | hx
          · exact ht
          · exact hmem x hx
        · intro b hb hcard hin
          by_cases htb : t ∈ b
          · obtain ⟨c, rfl⟩ := Multiset.exists_cons_of_mem htb
            have hc := (Multiset.cons_le_cons_iff t).mp hb
            rw [Multiset.card_cons] at hcard
            obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp
              (show 0 < c.card by omega)
            have xpos := hpos x (hmem x (Multiset.mem_of_le hc hx))
            have lower : 0 < c.sum := by
              obtain ⟨d, rfl⟩ := Multiset.exists_cons_of_mem hx
              rw [Multiset.sum_cons]
              omega
            have upper : c.sum ≤ a.sum := by
              obtain ⟨d, rfl⟩ := Multiset.le_iff_exists_add.mp hc
              rw [Multiset.sum_add]
              omega
            rw [Multiset.sum_cons] at hin
            exact ht' ⟨t + c.sum, hin, by omega, by omega⟩
          · exact havoid b ((Multiset.le_cons_of_notMem htb).mp hb) hcard hin
  obtain ⟨a, ha, hmem, havoid⟩ := aux m
  obtain ⟨b, hb, hcard, hin⟩ := hs a ha hmem
  exact havoid b hb hcard hin

/-- A support size from the spectrum lies within a bounded distance above
the middle layer for each sufficiently large rank. -/
theorem finiteSums_central {S : Set ℕ} {m : ℕ} (h1 : 1 ∈ S)
    (hpos : ∀ k ∈ S, 0 < k) (hs : FiniteSumsProperty S m) :
    ∃ D : ℕ, ∀ n ≥ 2 * (D + 1),
      ∃ s ∈ S, n / 2 ≤ s ∧ s ≤ n / 2 + D ∧ s ≤ n := by
  obtain ⟨D, hD⟩ := finiteSums_boundedGaps hpos hs
  have aux (k : ℕ) (hk : 1 ≤ k) : ∃ s ∈ S, k ≤ s ∧ s ≤ k + D := by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨1, h1, le_rfl, by omega⟩
    | succ k _ ih =>
        obtain ⟨s, hs', hks, hsk⟩ := ih
        by_cases h : k = s
        · obtain ⟨u, hu, hu', hu''⟩ := hD s hs'
          exact ⟨u, hu, by omega, by omega⟩
        · exact ⟨s, hs', by omega, by omega⟩
  refine ⟨D, fun n hn => ?_⟩
  obtain ⟨s, hmem, hlow, hhigh⟩ := aux (n / 2) (by omega)
  exact ⟨s, hmem, hlow, hhigh, by omega⟩

open Finset

variable {α : Type*}

/-- A single colour on the `r`-subsets of some `n` points of `U`. -/
def MonoLayer (f : Finset α → Prop) (U : Finset α) (r n : ℕ) (colour : Prop) : Prop :=
  ∃ T ⊆ U, #T = n ∧ ∀ A ⊆ T, #A = r → (f A ↔ colour)

private lemma MonoLayer.zero (f : Finset α → Prop) (U : Finset α) (r : ℕ)
    (colour : Prop) : MonoLayer f U (r+1) 0 colour := by
  refine ⟨∅, empty_subset U, rfl, fun A hA hcard => ?_⟩
  have h := card_le_card hA
  rw [card_empty] at h
  omega

private lemma MonoLayer.mono {f : Finset α → Prop} {U V : Finset α} {r n : ℕ}
    {colour : Prop} (h : MonoLayer f V r n colour) (hVU : V ⊆ U) :
    MonoLayer f U r n colour := by
  obtain ⟨T, hT, hcard, ht⟩ := h
  exact ⟨T, hT.trans hVU, hcard, ht⟩

private lemma MonoLayer.extend [DecidableEq α] {f : Finset α → Prop}
    {U V : Finset α} {x : α} {r n : ℕ} {colour : Prop}
    (h : MonoLayer f V (r+1) n colour) (hx : x ∈ U) (hV : V ⊆ U.erase x)
    (hxcol : ∀ A ⊆ V, #A = r → (f (insert x A) ↔ colour)) :
    MonoLayer f U (r+1) (n+1) colour := by
  obtain ⟨T, hT, hcard, ht⟩ := h
  have hxT : x ∉ T := fun h => notMem_erase x U (hV (hT h))
  refine ⟨insert x T, insert_subset hx (hT.trans (hV.trans (erase_subset x U))),
    (card_insert_of_notMem hxT).trans (congrArg Nat.succ hcard), fun A hA ha => ?_⟩
  by_cases hxA : x ∈ A
  · have hA' : A.erase x ⊆ V := (subset_insert_iff.mp hA).trans hT
    have hp := hxcol _ hA' (by rw [card_erase_of_mem hxA, ha]; omega)
    rwa [insert_erase hxA] at hp
  · exact ht A ((subset_insert_iff_of_notMem hxA).mp hA) ha

/-- Finite two-colour hypergraph Ramsey theorem with distinct target sizes. -/
theorem support_ramsey (r k l : ℕ) :
    ∃ N : ℕ, ∀ (α : Type*) (f : Finset α → Prop) (U : Finset α), N ≤ #U →
      MonoLayer f U r k True ∨ MonoLayer f U r l False := by
  classical
  induction r generalizing k l with
  | zero =>
    refine ⟨max k l, fun α f U hU => ?_⟩
    by_cases he : f ∅
    · obtain ⟨T,hT,hC⟩ := exists_subset_card_eq (show k ≤ #U by omega)
      exact Or.inl ⟨T,hT,hC,fun A _ ha => by simp [card_eq_zero.mp ha, he]⟩
    · obtain ⟨T,hT,hC⟩ := exists_subset_card_eq (show l ≤ #U by omega)
      exact Or.inr ⟨T,hT,hC,fun A _ ha => by simp [card_eq_zero.mp ha, he]⟩
  | succ r ih =>
    induction k generalizing l with
    | zero => exact ⟨0,fun α f U _ => Or.inl (MonoLayer.zero f U r True)⟩
    | succ k hk =>
      induction l with
      | zero => exact ⟨0,fun α f U _ => Or.inr (MonoLayer.zero f U r False)⟩
      | succ l hl =>
        obtain ⟨p,hp⟩ := hk (l+1)
        obtain ⟨q,hq⟩ := hl
        obtain ⟨N,hN⟩ := ih p q
        refine ⟨N+1, fun α f U hU => ?_⟩
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #U by omega)
        rcases hN α (fun A => f (insert x A)) (U.erase x)
            (by rw [card_erase_of_mem hx]; omega) with
          ⟨V,hV,hC,hcol⟩ | ⟨V,hV,hC,hcol⟩
        · rcases hp α f V (le_of_eq hC.symm) with h | h
          · exact Or.inl (h.extend hx hV hcol)
          · exact Or.inr (h.mono (hV.trans (erase_subset x U)))
        · rcases hq α f V (le_of_eq hC.symm) with h | h
          · exact Or.inl (h.mono (hV.trans (erase_subset x U)))
          · exact Or.inr (h.extend hx hV hcol)

/-- Homogenize a single predicate on all subset sizes up to `r`. -/
theorem support_uniform_layers (r n : ℕ) :
    ∃ N : ℕ, ∀ (α : Type*) (f : Finset α → Prop) (U : Finset α), N ≤ #U →
      ∃ T ⊆ U, #T = n ∧ ∀ A ⊆ T, ∀ B ⊆ T, #A = #B → #A ≤ r → (f A ↔ f B) := by
  induction r generalizing n with
  | zero =>
    refine ⟨n, fun α f U hU => ?_⟩
    obtain ⟨T,hT,hC⟩ := exists_subset_card_eq hU
    refine ⟨T,hT,hC,fun A _ B _ he hr => ?_⟩
    rw [card_eq_zero.mp (by omega : #A = 0), card_eq_zero.mp (by omega : #B = 0)]
  | succ r ih =>
    obtain ⟨p,hp⟩ := ih n
    obtain ⟨N,hN⟩ := support_ramsey (r+1) p p
    refine ⟨N, fun α f U hU => ?_⟩
    obtain ⟨colour,V,hV,hC,hcol⟩ : ∃ c : Prop, MonoLayer f U (r+1) p c := by
      rcases hN α f U hU with h | h
      · exact ⟨True,h⟩
      · exact ⟨False,h⟩
    obtain ⟨T,hT,hD,ht⟩ := hp α f V hC.ge
    refine ⟨T,hT.trans hV,hD,fun A hA B hB he hr => ?_⟩
    by_cases h : #A ≤ r
    · exact ht A hA B hB he h
    · exact (hcol A (hA.trans hT) (by omega)).trans (hcol B (hB.trans hT) (by omega)).symm

/-- On a large enough basis, the existence of a point with a given support
depends only on the cardinality of that support after Ramsey selection. -/
theorem support_homogeneous (n : ℕ) :
    ∃ N : ℕ, ∀ (α : Type*) (f : Finset α → Prop) (U : Finset α), N ≤ #U →
      ∃ T ⊆ U, #T = n ∧ ∀ A ⊆ T, ∀ B ⊆ T, #A = #B → (f A ↔ f B) := by
  obtain ⟨N,hN⟩ := support_uniform_layers n n
  refine ⟨N, fun α f U hU => ?_⟩
  obtain ⟨T,hT,hC,ht⟩ := hN α f U hU
  exact ⟨T,hT,hC,fun A hA B hB he => ht A hA B hB he ((card_le_card hA).trans hC.le)⟩

/-- Repeated selection also permits a bounded natural-valued colouring,
e.g. support multiplicities. The bound is only needed on subsets of
size at most the target size. -/
theorem support_multiplicity_ramsey (n K : ℕ) :
    ∃ N : ℕ, ∀ (α : Type*) (f : Finset α → ℕ) (U : Finset α), N ≤ #U →
      (∀ A ⊆ U, #A ≤ n → f A ≤ K) →
      ∃ T ⊆ U, #T = n ∧ ∀ A ⊆ T, ∀ B ⊆ T, #A = #B → f A = f B := by
  induction K with
  | zero =>
    refine ⟨n, fun α f U hU h => ?_⟩
    obtain ⟨T,hT,hC⟩ := exists_subset_card_eq hU
    refine ⟨T,hT,hC,fun A hA B hB _ => ?_⟩
    have h1 := h A (hA.trans hT) ((card_le_card hA).trans hC.le)
    have h2 := h B (hB.trans hT) ((card_le_card hB).trans hC.le)
    omega
  | succ K ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨N,hN⟩ := support_homogeneous p
    refine ⟨N, fun α f U hU h => ?_⟩
    obtain ⟨V,hV,hC,hcol⟩ := hN α (fun A => f A = K+1) U hU
    obtain ⟨T,hT,hD,ht⟩ := hp α (fun A => min (f A) K) V hC.ge
      (fun _ _ _ => min_le_right _ _)
    refine ⟨T,hT.trans hV,hD,fun A hA B hB he => ?_⟩
    have h1 := h A ((hA.trans hT).trans hV) ((card_le_card hA).trans hD.le)
    have h2 := h B ((hB.trans hT).trans hV) ((card_le_card hB).trans hD.le)
    have h3 := ht A hA B hB he
    have h4 := hcol A (hA.trans hT) B (hB.trans hT) he
    omega

end ProofLab.GeGrowth
