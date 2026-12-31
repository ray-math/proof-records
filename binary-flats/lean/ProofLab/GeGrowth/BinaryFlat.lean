import ProofLab.GeGrowth.Recovery
import ProofLab.GeGrowth.Greedy
import ProofLab.GeGrowth.Threshold

/-! # Finite binary-flat extraction from distinct fundamental supports

The conclusion is uniform in the ambient matroid. There is no hypothesis
on how often a word occurs outside the chosen representatives.
-/

namespace ProofLab.GeGrowth
open Finset Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {M : Matroid V}
    {L d : ℕ} {T : Label L d} {B : Finset V}

def supportWord (M : Matroid V) (B : Finset V) (x : V) (i : Fin B.card) : Bool :=
  decide ((B.equivFin.symm i).val ∈ fSupport M B x)

omit [Fintype V] in
theorem supportWord_inj {x z : V} (h : supportWord M B x = supportWord M B z) :
    fSupport M B x = fSupport M B z := by
  ext e
  by_cases he : e ∈ B
  · have hi := congrFun h (B.equivFin ⟨e, he⟩)
    simpa [supportWord] using hi
  · simp only [mem_fSupport, he, false_and]

omit [Fintype V] [DecidableEq V] in
lemma Label.Copy.anchor_indep {x : Fin d → V} (c : T.Copy M x) :
    Function.Injective x ∧ M.Indep (Set.range x) := by
  have hx : c.f ∘ T.mark = x := funext c.at_mark
  constructor
  · rw [← hx]
    exact c.inj.comp c.mark_inj
  · have hi := (c.indep _).mp c.base.indep
    rw [Label.anchor, coe_image, coe_univ, Set.image_image] at hi
    simpa only [
      Set.image_univ, ← Function.comp_def, hx] using hi

/-- Lemma 3 in finite, uniform form. A copy carries the actual embedding
and the independent distinguished tuple, so no labelling is assumed. -/
theorem binary_flat_threshold (L d : ℕ) (hd : 2 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (M : Matroid V) (B R : Finset V), N ≤ #B →
      M.E = Set.univ → M.IsBase (B : Set V) →
      (∀ X : Set V, M.Indep X → X.ncard = d → (M.closure X).ncard ≤ L) →
      Set.InjOn (fSupport M B) (R : Set V) →
      log (Fintype.card V) ≤ B.card * (log 2 + ε) →
      L < R.card → B.card * (log 2 - ε) ≤ log ((R.card-L : ℕ) : ℝ) →
      ∃ (T : Label L d) (x : Fin d → V), Nonempty (T.Copy M x) ∧ Binary T.N := by
  classical
  obtain ⟨δ, hδ, gap⟩ := finite_gap L
  obtain ⟨ε, he, N, hN, sizes⟩ := counting_threshold (Fintype.card (Label L d)) L d hd hδ
  refine ⟨ε, he, max N d, ?_⟩
  intro V _ _ M B R hn hg hB hsize hinj hK hr hl
  have hnd : d ≤ (B : Set V).ncard := by rw [Set.ncard_coe_finset]; omega
  obtain ⟨X, hX, hx⟩ := greedy_tuples_of_rank (R := R) hg hB hnd hsize
  have hp : X.Nonempty := card_pos.mp ((pow_pos (Nat.sub_pos_of_lt hr) d).trans_le hX)
  have : Nonempty ↥X := hp.to_subtype
  have hrep : ∀ k l : ↥X, ∀ i, supportWord M B (k.val i) = supportWord M B (l.val i) →
      k.val i = l.val i := by
    intro k l i h
    exact hinj ((hx k.val k.property).2.2 i) ((hx l.val l.property).2.2 i) (supportWord_inj h)
  have hcopy : ∀ k : ↥X, ∃ T : Label L d, Nonempty (T.Copy M k.val) := by
    intro k
    obtain ⟨ha, hb, _⟩ := hx k.val k.property
    exact exists_copy ha hb (hsize _ hb (by rw [Set.ncard_range_of_injective ha]; simp))
  obtain ⟨T,P,hc⟩ := Label.pack (supportWord M B) Subtype.val Subtype.val_injective hrep hcopy
  rw [Fintype.card_coe] at hc
  have hk : 0 < Fintype.card V := (Nat.zero_lt_of_lt hr).trans_le (card_le_univ _)
  obtain ⟨h₀,h₁⟩ := sizes B.card (by omega) _ _ P.m hk hK hr hl P.pos (hX.trans hc)
  let j : Fin P.m := ⟨0,P.pos⟩
  refine ⟨T, P.tup j, ⟨P.lab j⟩, gap T.h T.N T.anchor _ P.batch
    (P.fits (by omega) ?_ h₀ h₁)⟩
  intro D hD i e
  apply fSupport_no_singleton (U := B) (i := (B.equivFin.symm i).val)
    ((P.lab j).circ D hD) _ e
  intro z
  change z ∈ Label.row (P.lab j) (supportWord M B) i ↔ _
  simp only [Label.row_bit, supportWord, decide_eq_true_eq]

/-- A binary rank-d flat on the native ground type, without the labelling. -/
theorem binary_flat (L d : ℕ) (hd : 2 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (M : Matroid V) (B R : Finset V), N ≤ #B →
      M.E = Set.univ → M.IsBase (B : Set V) →
      (∀ X : Set V, M.Indep X → X.ncard = d → (M.closure X).ncard ≤ L) →
      Set.InjOn (fSupport M B) (R : Set V) →
      log (Fintype.card V) ≤ B.card * (log 2 + ε) →
      L < R.card → B.card * (log 2 - ε) ≤ log ((R.card-L : ℕ) : ℝ) →
      ∃ x : Fin d → V, Function.Injective x ∧ M.Indep (Set.range x) ∧
        Binary (M.restrictSubtype (M.closure (Set.range x))) := by
  obtain ⟨ε, hε, N, good⟩ := binary_flat_threshold L d hd
  refine ⟨ε, hε, N, ?_⟩
  intro V _ _ M B R hn hg hB hl hR hK hr hlow
  obtain ⟨_,x,⟨c⟩,hb⟩ := good V M B R hn hg hB hl hR hK hr hlow
  exact ⟨x, c.anchor_indep.1, c.anchor_indep.2, c.binary_closure hb⟩

end
end ProofLab.GeGrowth
