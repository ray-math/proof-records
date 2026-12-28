import ProofLab.Erdos1011N41GraphCaseS10A4L5
import ProofLab.Erdos1011N41GraphCaseS10A4L7
import ProofLab.Erdos1011N41GraphCaseS10A4L9
import ProofLab.Erdos1011N41GraphCaseS10A5L5Pulled
import ProofLab.Erdos1011N41GraphCaseS10A5L7Pulled
import ProofLab.Erdos1011N41GraphCaseS10A5L9Pulled
import ProofLab.Erdos1011N41GraphCaseS10A6L7EdgePulled
import ProofLab.Erdos1011N41GraphCaseS10A7L5EdgePulled
import ProofLab.Erdos1011OddCycleEdgeCap
import ProofLab.Erdos1011ExteriorClassification
import ProofLab.Erdos1011ActualRichBranchCompact
import CycleExteriorTwo
namespace ProofLab.Erdos1011N41
open Erdos1011 SimpleGraph

-- Explicit remaining graph-case premise; no axiom or unverified proof.
def TenStarPulledBound : Prop :=
  ∀ {H : SimpleGraph (Fin 41)} [DecidableRel H.Adj] {u v : Fin 41},
    HighExtremal 5 41 H → H.Adj u v →
    (∀ K a b, (K, (a, b)) ∈ HighExtremalEdgePairs 5 41 → degreeSumPair (K, (a,b)) ≤ degreeSumPair (H,(u,v))) →
    DistinctSupportsOn H u v (edgeSideASet H u v) →
    DistinctSupportsOn H u v (edgeSideBSet H u v) →
    (residualSet H u v).ncard = 10 →
    ∀ (f : Fin 10 ↪ Fin 41), Set.range f = residualSet H u v →
    cycleGraph 10 5 ≤ H.comap f →
    (∀ I : Finset (Fin 10), (H.comap f).IsIndepSet (I : Set (Fin 10)) → I.card ≤ 6) →
    (H.comap f).edgeFinset.card ≤ 19 →
    Erdos1011ExteriorNoMatching 5 (H.comap f) → edgeCount H ≤ 311

theorem erdos1011_ten_branch_41_of_last_graph (hstar : TenStarPulledBound) :
    Erdos1011.Five.ResidualBranchBound 41 10 := by
  intro H u v hH huv hD hA hB hs
  classical
  change edgeCount H ≤ 311
  obtain ⟨ell,hlo,hhi,hodd,f,hr,hcycle⟩ := Erdos1011.kernel_high_five_spanning_odd_cycle hH.1 huv hs
  obtain ⟨a,ha⟩ := hodd
  have hell : ell = 5 ∨ ell = 7 ∨ ell = 9 := by omega
  have hlow : 2 ≤ ell := by omega
  have hle : ell ≤ 10 := by omega
  let K := H.comap f
  have htri := hH.1.1.comap (SimpleGraph.Embedding.comap f H).isContained
  have hcyc : cycleGraph 10 ell ≤ K := fun x y h => hcycle h
  have compat := degreeCompatible_of_degree_sum_max hH huv hD hA hB
  obtain ⟨hAi,hBi,hcompat,hsurEq⟩ := Erdos1011.Extension.pulled_support_data H hH.1.1 f hr compat
  have hcovA := erdos1011_pulledA_coverage hH huv f hr
  have hcovB := erdos1011_actual_pulledB_coverage hH huv f hr
  obtain ⟨hrichA,hrichB⟩ := erdos1011_actual_pulled_rich hH huv f hr
  have heq := erdos1011_actual_comap_card_eq_induce_card f hr
  have finish (hsum : K.edgeFinset.card +
      supportSurplus (kernelPullSupportFamilyEmbedding f (supportFamilyA H u v))
        (kernelPullSupportFamilyEmbedding f (supportFamilyB H u v)) ≤ 71) : edgeCount H ≤ 311 := by
    change (H.comap f).edgeFinset.card + _ ≤ 71 at hsum
    have bound := Erdos1011.upper_of_residual_terms hH huv hA hB
      (e := (H.induce (residualFinset H u v : Set (Fin 41))).edgeFinset.card)
      (q := 71 - (H.induce (residualFinset H u v : Set (Fin 41))).edgeFinset.card)
      le_rfl (by rw [hsurEq]; omega)
    rw [hs] at bound
    omega
  have hw := erdos1011_weight16_eq_card_decode_10
  have cap := fun (I : Finset (Fin 10)) (hi : K.IsIndepSet (I : Set (Fin 10))) =>
    Erdos1011.Extension.cycle_independent hlow hle
      (fun u hu v hv hne hadj => hi hu hv hne (hcyc hadj))
  have hAU := fun {alpha : Nat} (hc : ∀ I : Finset (Fin 10), K.IsIndepSet (I : Set (Fin 10)) → I.card ≤ alpha) =>
    erdos1011_lp_graph_actual_universe hlow hle hcyc hw
      (fun I hi => ⟨(hAi I hi).1,(hAi I hi).2,hc I (hAi I hi).2⟩)
  have hBU := fun {alpha : Nat} (hc : ∀ I : Finset (Fin 10), K.IsIndepSet (I : Set (Fin 10)) → I.card ≤ alpha) =>
    erdos1011_lp_graph_actual_universe hlow hle hcyc hw
      (fun I hi => ⟨(hBi I hi).1,(hBi I hi).2,hc I (hBi I hi).2⟩)
  rcases hell with rfl | rfl | rfl
  · have he21 : K.edgeFinset.card ≤ 21 := Erdos1011.edges_of_pentagon (by decide : 5 ≤ 10) (by decide) htri hcyc
    by_cases hc4 : ∀ I : Finset (Fin 10), K.IsIndepSet (I : Set (Fin 10)) → I.card ≤ 4
    · exact finish (erdos1011_n41_s10a4l5_graph_case htri hcyc hc4 he21 (hAU hc4) (hBU hc4) hcompat hcovA hcovB hrichA hrichB)
    · by_cases hc5 : ∀ I : Finset (Fin 10), K.IsIndepSet (I : Set (Fin 10)) → I.card ≤ 5
      · exact erdos1011_n41_s10a5l5_pulled_bound hH huv hD hA hB hs f hr hcyc hc5 he21
      · by_cases hc6 : ∀ I : Finset (Fin 10), K.IsIndepSet (I : Set (Fin 10)) → I.card ≤ 6
        · have he19 : K.edgeFinset.card ≤ 19 := by
            rcases Erdos1011.Extension.cycle_exterior_two_dichotomy (by decide : 2 ≤ 5) (by decide : 5 ≤ 10) K htri hcyc with h | h
            · exact False.elim (hc5 h)
            · exact h
          push_neg at hc5
          obtain ⟨J,hJ,hlarge⟩ := hc5
          have hext := erdos1011_large_indep_exterior_noMatching (by decide : 2 ≤ 5) (by decide : 5 ≤ 10) hcyc hJ (by omega)
          exact hstar hH huv hD hA hB hs f hr hcyc hc6 he19 hext
        · push_neg at hc6
          obtain ⟨J,hJ,hlarge⟩ := hc6
          have hext := erdos1011_large_indep_exterior_edgeless (by decide : 2 ≤ 5) (by decide : 5 ≤ 10) hcyc hJ (by omega)
          have he15 : K.edgeFinset.card ≤ 15 := erdos1011_exterior_edgeless_incidence (by decide : 2 ≤ 5) (by decide : 5 ≤ 10) htri hcyc hext
          exact erdos1011_n41_s10a7l5edge_pulled_bound hH huv hD hA hB hs f hr hcyc cap he15 hext
  · have he21 : K.edgeFinset.card ≤ 21 := erdos1011_cycle_incidence_mantel (by decide : 2 ≤ 7) (by decide : 7 ≤ 10) htri hcyc
    by_cases hc4 : ∀ I : Finset (Fin 10), K.IsIndepSet (I : Set (Fin 10)) → I.card ≤ 4
    · exact finish (erdos1011_n41_s10a4l7_graph_case htri hcyc hc4 he21 (hAU hc4) (hBU hc4) hcompat hcovA hcovB hrichA hrichB)
    · by_cases hc5 : ∀ I : Finset (Fin 10), K.IsIndepSet (I : Set (Fin 10)) → I.card ≤ 5
      · exact erdos1011_n41_s10a5l7_pulled_bound hH huv hD hA hB hs f hr hcyc hc5 he21
      · push_neg at hc5
        obtain ⟨J,hJ,hlarge⟩ := hc5
        have hext := erdos1011_large_indep_exterior_edgeless (by decide : 2 ≤ 7) (by decide : 7 ≤ 10) hcyc hJ (by omega)
        have he19 : K.edgeFinset.card ≤ 19 := erdos1011_exterior_edgeless_incidence (by decide : 2 ≤ 7) (by decide : 7 ≤ 10) htri hcyc hext
        exact erdos1011_n41_s10a6l7edge_pulled_bound hH huv hD hA hB hs f hr hcyc cap he19 hext
  · have he21 := erdos1011_c9_edge_cap_10 htri hcyc
    by_cases hc4 : ∀ I : Finset (Fin 10), K.IsIndepSet (I : Set (Fin 10)) → I.card ≤ 4
    · exact finish (erdos1011_n41_s10a4l9_graph_case htri hcyc hc4 he21 (hAU hc4) (hBU hc4) hcompat hcovA hcovB hrichA hrichB)
    · exact erdos1011_n41_s10a5l9_pulled_bound hH huv hD hA hB hs f hr hcyc cap he21

#print axioms erdos1011_ten_branch_41_of_last_graph
end ProofLab.Erdos1011N41
