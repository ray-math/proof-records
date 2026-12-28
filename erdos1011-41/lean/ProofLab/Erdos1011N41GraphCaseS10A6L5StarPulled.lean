import ProofLab.Erdos1011N41GraphCaseS10A6L5StarActual
import ProofLab.Erdos1011N41StructuredCapsCombined
namespace ProofLab.Erdos1011N41
open Erdos1011 SimpleGraph

theorem erdos1011_n41_s10a6l5star_pulled_bound
    {H : SimpleGraph (Fin 41)} [DecidableRel H.Adj] {u v : Fin 41}
    (hH : HighExtremal 5 41 H) (huv : H.Adj u v)
    (hD : ∀ K a b, (K, (a, b)) ∈ HighExtremalEdgePairs 5 41 → degreeSumPair (K, (a,b)) ≤ degreeSumPair (H,(u,v)))
    (hA : DistinctSupportsOn H u v (edgeSideASet H u v))
    (hB : DistinctSupportsOn H u v (edgeSideBSet H u v))
    (hs : (residualSet H u v).ncard = 10)
    (f : Fin 10 ↪ Fin 41) (hr : Set.range f = residualSet H u v)
    (hcyc : cycleGraph 10 5 ≤ H.comap f)
    (hcap : ∀ I : Finset (Fin 10), (H.comap f).IsIndepSet (I : Set (Fin 10)) → I.card ≤ 6)
    (hedge : (H.comap f).edgeFinset.card ≤ 19)
    (hext : Erdos1011ExteriorNoMatching 5 (H.comap f)) : edgeCount H ≤ 311 := by
  by_contra! hbad
  have compat := degreeCompatible_of_degree_sum_max hH huv hD hA hB
  obtain ⟨hAi,hBi,hcompat,hsurEq⟩ := Erdos1011.Extension.pulled_support_data H hH.1.1 f hr compat
  have hcovA := erdos1011_pulledA_coverage hH huv f hr
  have hcovB := erdos1011_actual_pulledB_coverage hH huv f hr
  obtain ⟨hrichA,hrichB⟩ := erdos1011_actual_pulled_rich hH huv f hr
  have htri := hH.1.1.comap (SimpleGraph.Embedding.comap f H).isContained
  have hw := erdos1011_weight16_eq_card_decode_10
  have hAu := erdos1011_lp_graph_actual_universe (by decide : 2 ≤ 5) (by decide : 5 ≤ 10) hcyc hw
    (fun I hi => ⟨(hAi I hi).1,(hAi I hi).2,hcap I (hAi I hi).2⟩)
  have hBu := erdos1011_lp_graph_actual_universe (by decide : 2 ≤ 5) (by decide : 5 ≤ 10) hcyc hw
    (fun I hi => ⟨(hBi I hi).1,(hBi I hi).2,hcap I (hBi I hi).2⟩)
  have heq := erdos1011_actual_comap_card_eq_induce_card f hr
  have hcaps : (H.comap f).edgeFinset.card +
      supportSurplus (kernelPullSupportFamilyEmbedding f (supportFamilyA H u v)) (kernelPullSupportFamilyEmbedding f (supportFamilyB H u v)) ≤ 72 →
      ((erdos1011EncodeFamily 10 (kernelPullSupportFamilyEmbedding f (supportFamilyA H u v))).card ≤ 14 ∧
       (erdos1011EncodeFamily 10 (kernelPullSupportFamilyEmbedding f (supportFamilyB H u v))).card ≤ 15) ∨
      ((erdos1011EncodeFamily 10 (kernelPullSupportFamilyEmbedding f (supportFamilyA H u v))).card ≤ 15 ∧
       (erdos1011EncodeFamily 10 (kernelPullSupportFamilyEmbedding f (supportFamilyB H u v))).card ≤ 14) := by
    intro htotal
    exact structured_actual_caps_combined_41 hH huv hA hB hs hbad (e := (H.induce (residualFinset H u v : Set (Fin 41))).edgeFinset.card) (q := supportSurplus (supportFamilyA H u v) (supportFamilyB H u v)) (by rwa [← heq,hsurEq]) le_rfl le_rfl f
  have hsum := erdos1011_n41_s10a6l5star_graph_case_actual htri hcyc hcap hedge hext hAu hBu hcompat hcaps hcovA hcovB hrichA hrichB
  have bound := Erdos1011.upper_of_residual_terms hH huv hA hB
    (e := (H.induce (residualFinset H u v : Set (Fin 41))).edgeFinset.card)
    (q := 71 - (H.induce (residualFinset H u v : Set (Fin 41))).edgeFinset.card)
    le_rfl (by rw [hsurEq]; omega)
  rw [hs] at bound
  omega

#print axioms erdos1011_n41_s10a6l5star_pulled_bound
end ProofLab.Erdos1011N41
