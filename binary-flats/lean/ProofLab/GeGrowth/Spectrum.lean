import ProofLab.GeGrowth.Support
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A coherent support spectrum

Stone's support argument, from the disjoint-union rule to a single size
spectrum usable at every rank. The finite traces are chosen by an ultrafilter
on the natural numbers. No embeddings between the ambient examples are assumed.
-/

namespace ProofLab.GeGrowth

open Finset Filter

/-- The matroid input. Any m disjoint nonempty supports contain at least two
whose union is again a support. -/
def DisjointSupportUnion {α : Type*} [DecidableEq α] (U : Finset α)
    (f : Finset α → Prop) (m : ℕ) : Prop :=
  ∀ A : Finset (Finset α), #A = m →
    (∀ a ∈ A, a ⊆ U ∧ a.Nonempty ∧ f a) →
    (A : Set (Finset α)).PairwiseDisjoint id →
    ∃ B ⊆ A, 2 ≤ #B ∧ f (B.biUnion id)

/-- Pack a multiset of positive sizes into disjoint nonempty sets. -/
private theorem pack_sizes {α : Type*} [DecidableEq α] (U : Finset α)
    (sizes : Multiset ℕ) (hpos : ∀ k ∈ sizes, 0 < k) (ht : sizes.sum ≤ #U) :
    ∃ A : Finset (Finset α), (∀ a ∈ A, a ⊆ U ∧ a.Nonempty) ∧
      (A : Set (Finset α)).PairwiseDisjoint id ∧ A.val.map card = sizes := by
  induction sizes using Multiset.induction_on generalizing U with
  | empty => exact ⟨∅, by simp, by simp, rfl⟩
  | @cons k sizes ih =>
    rw [Multiset.sum_cons] at ht
    obtain ⟨a, ha, hcard⟩ := exists_subset_card_eq (show k ≤ #U by omega)
    have ha' : a.Nonempty := card_pos.mp (hcard.symm ▸ hpos _ (Multiset.mem_cons_self _ _))
    obtain ⟨A,hA,hdis,hmap⟩ := ih (U \ a)
      (fun j hj => hpos _ (Multiset.mem_cons_of_mem hj)) (by rw [card_sdiff_of_subset ha]; omega)
    have hd (b) (hb : b ∈ A) : Disjoint a b :=
      (subset_sdiff.mp (hA b hb).1).2.symm
    have hn : a ∉ A := by
      intro h
      obtain ⟨x,hx⟩ := ha'
      exact disjoint_left.mp (hd a h) hx hx
    refine ⟨insert a A, ?_, ?_, ?_⟩
    · intro b hb
      rcases mem_insert.mp hb with rfl | h
      · exact ⟨ha,ha'⟩
      · exact ⟨(hA b h).1.trans sdiff_subset, (hA b h).2⟩
    · rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (show a ∉ (A : Set _) from hn)]
      exact ⟨hdis,hd⟩
    · rw [insert_val_of_notMem hn, Multiset.map_cons, hmap, hcard]

/-- On every finite initial segment, one stage of a sequence of spectra
agrees exactly with the limiting spectrum on the entire segment. -/
theorem spectrum_diagonal (s : ℕ → Set ℕ) :
    ∃ S : Set ℕ, ∀ n : ℕ, ∃ k ≥ n, ∀ j ≤ n, (j ∈ S ↔ j ∈ s k) := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let S : Set ℕ := {j | ∀ᶠ k in (u : Filter ℕ), j ∈ s k}
  have h (j : ℕ) : ∀ᶠ k in (u : Filter ℕ), (j ∈ S ↔ j ∈ s k) := by
    rcases u.mem_or_compl_mem {k | j ∈ s k} with hp | hn
    · have h' : ∀ᶠ k in (u : Filter ℕ), j ∈ s k := hp
      exact h'.mono fun _ hk => iff_of_true h' hk
    · have h' : ∀ᶠ k in (u : Filter ℕ), j ∉ s k := hn
      have hnot : j ∉ S := Ultrafilter.compl_mem_iff_notMem.mp hn
      exact h'.mono fun _ hk => iff_of_false hnot hk
  refine ⟨S, fun n => ?_⟩
  have ha : ∀ᶠ k in (u : Filter ℕ), ∀ j ∈ range (n+1), (j ∈ S ↔ j ∈ s k) :=
    (eventually_all_finset _).mpr fun j _ => h j
  have hb : ∀ᶠ k in (u : Filter ℕ), n ≤ k :=
    (eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)
  obtain ⟨k,hk,hk'⟩ := (hb.and ha).exists
  exact ⟨k,hk,fun j hj => hk' j (mem_range.mpr (by omega))⟩

variable {ι : Type*} {α : ι → Type*}
    (B : ∀ i, Finset (α i)) (p : ∀ i, Finset (α i) → Prop)

/-- All finite traces of S occur on some selected basis subset. -/
def RealizesSizes (S : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ i, ∃ T ⊆ B i, #T = n ∧
    ∀ A ⊆ T, A.Nonempty → (p i A ↔ #A ∈ S)

/-- Choose a single set of positive sizes working at every rank. -/
theorem support_spectrum (hun : ∀ n : ℕ, ∃ i, n ≤ #(B i))
    (hone : ∀ i, ∀ x ∈ B i, p i {x}) :
    ∃ S : Set ℕ, 1 ∈ S ∧ (∀ k ∈ S, 0 < k) ∧ RealizesSizes B p S := by
  have sel (n : ℕ) : ∃ i, ∃ T ⊆ B i, #T = n ∧
      ∀ A ⊆ T, ∀ C ⊆ T, #A = #C → (p i A ↔ p i C) := by
    obtain ⟨N,hN⟩ := support_homogeneous n
    obtain ⟨i,hi⟩ := hun N
    exact ⟨i,hN (α i) (p i) (B i) hi⟩
  choose i T hT hc hhom using sel
  let s : ℕ → Set ℕ := fun n => {j | 0 < j ∧ ∃ A ⊆ T n, #A = j ∧ p (i n) A}
  obtain ⟨S,hS⟩ := spectrum_diagonal s
  refine ⟨S, ?_, ?_, ?_⟩
  · obtain ⟨k,hk,hk'⟩ := hS 1
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(T k) by rw [hc]; omega)
    exact (hk' 1 le_rfl).mpr ⟨by decide,{x},singleton_subset_iff.mpr hx,
      card_singleton _,hone _ x (hT k hx)⟩
  · intro j hj
    obtain ⟨k,_,hk'⟩ := hS j
    exact ((hk' j le_rfl).mp hj).1
  · intro n
    obtain ⟨k,hk,hk'⟩ := hS n
    obtain ⟨V,hV,hvc⟩ := exists_subset_card_eq (show n ≤ #(T k) by rwa [hc])
    refine ⟨i k,V,hV.trans (hT k),hvc,fun A hA hne => ?_⟩
    rw [hk' #A ((card_le_card hA).trans hvc.le)]
    constructor
    · exact fun hp => ⟨card_pos.mpr hne,A,hA.trans hV,rfl,hp⟩
    · rintro ⟨_,C,hC,hc',hp⟩
      exact (hhom k C hC A (hA.trans hV) hc').mp hp

variable [∀ i, DecidableEq (α i)] {m : ℕ}

/-- The disjoint-union condition implies the finite-sums condition,
including repetitions of support sizes. -/
theorem spectrum_finiteSums {S : Set ℕ} (hpos : ∀ k ∈ S, 0 < k)
    (hreal : RealizesSizes B p S)
    (hu : ∀ i, DisjointSupportUnion (B i) (p i) m) :
    FiniteSumsProperty S m := by
  intro a ha hmem
  obtain ⟨i,T,hT,hc,hocc⟩ := hreal a.sum
  obtain ⟨A,hA,hd,hmap⟩ := pack_sizes T a (fun k hk => hpos k (hmem k hk)) hc.ge
  have hap (t) (ht : t ∈ A) : p i t := by
    apply (hocc t (hA t ht).1 (hA t ht).2).mpr
    apply hmem
    rw [← hmap]
    exact Multiset.mem_map_of_mem _ ht
  have hcard : #A = m := by
    rw [← hmap, Multiset.card_map, card_val] at ha
    exact ha
  obtain ⟨C,hC,hCc,hCp⟩ := hu i A hcard
    (fun t ht => ⟨(hA t ht).1.trans hT,(hA t ht).2,hap t ht⟩) hd
  have hCT : C.biUnion id ⊆ T :=
    biUnion_subset.mpr fun t ht => (hA t (hC ht)).1
  have hne : (C.biUnion id).Nonempty := by
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < #C by omega)
    obtain ⟨x,hx⟩ := (hA t (hC ht)).2
    exact ⟨x, mem_biUnion.mpr ⟨t,ht,hx⟩⟩
  have hdis : (C : Set (Finset (α i))).PairwiseDisjoint id :=
    fun _ hx _ hy hne => hd (hC hx) (hC hy) hne
  have hout := (hocc _ hCT hne).mp hCp
  rw [card_biUnion hdis] at hout
  refine ⟨C.val.map card, ?_, by rwa [Multiset.card_map,card_val],hout⟩
  rw [← hmap]
  exact Multiset.map_le_map (val_le_iff.mpr hC)

/-- A single-rank abundance result on actual support labels. -/
theorem support_central_layers (hun : ∀ n : ℕ, ∃ i, n ≤ #(B i))
    (hone : ∀ i, ∀ x ∈ B i, p i {x})
    (hu : ∀ i, DisjointSupportUnion (B i) (p i) m) :
    ∃ D : ℕ, ∀ n ≥ 2 * (D + 1), ∃ i, ∃ T ⊆ B i, ∃ s : ℕ,
      #T = n ∧ n / 2 ≤ s ∧ s ≤ n / 2 + D ∧ s ≤ n ∧
      ∀ A ⊆ T, #A = s → p i A := by
  obtain ⟨S,h1,hpos,hreal⟩ := support_spectrum B p hun hone
  obtain ⟨D,hD⟩ := finiteSums_central h1 hpos (spectrum_finiteSums B p hpos hreal hu)
  refine ⟨D, fun n hn => ?_⟩
  obtain ⟨s,hs,hl,hh,hsn⟩ := hD n hn
  obtain ⟨i,T,hT,hc,hocc⟩ := hreal n
  refine ⟨i,T,hT,s,hc,hl,hh,hsn,fun A hA he => ?_⟩
  exact (hocc A hA (card_pos.mp (he.symm ▸ hpos s hs))).mpr (he.symm ▸ hs)

/-- Link the ambient support family to its chosen rank-n flat. The last
hypothesis just asks that distinct realized support labels inside T give
at least that many distinct support labels on the corresponding flat. -/
theorem support_spectrum_count (hun : ∀ n : ℕ, ∃ i, n ≤ #(B i))
    (hone : ∀ i, ∀ x ∈ B i, p i {x})
    (hu : ∀ i, DisjointSupportUnion (B i) (p i) m)
    {M : Type*} (rank : M → ℕ) (F : Set M) (supports : M → ℕ)
    (hflat : ∀ i, ∀ T ⊆ B i, ∃ x ∈ F, rank x = #T ∧
      ∀ W : Finset (Finset (α i)), (∀ A ∈ W, A ⊆ T ∧ p i A) → #W ≤ supports x) :
    ∃ S : Set ℕ, 1 ∈ S ∧ (∀ s ∈ S, 0 < s) ∧ FiniteSumsProperty S m ∧
      ∀ n : ℕ, ∃ x ∈ F, rank x = n ∧ ∀ s ∈ S, s ≤ n → n.choose s ≤ supports x := by
  obtain ⟨S,h1,hpos,hreal⟩ := support_spectrum B p hun hone
  refine ⟨S,h1,hpos,spectrum_finiteSums B p hpos hreal hu,fun n => ?_⟩
  obtain ⟨i,T,hT,hc,hocc⟩ := hreal n
  obtain ⟨x,hx,hr,hW⟩ := hflat i T hT
  refine ⟨x,hx,hr.trans hc,fun s hs _ => ?_⟩
  have hbound : #(T.powersetCard s) ≤ supports x := by
    apply hW
    intro A hA
    obtain ⟨hat,he⟩ := mem_powersetCard.mp hA
    exact ⟨hat,(hocc A hat (card_pos.mp (he.symm ▸ hpos s hs))).mpr (he.symm ▸ hs)⟩
  rwa [card_powersetCard,hc] at hbound

end ProofLab.GeGrowth
