import ProofLab.Erdos1011N41GraphBranches9Actual
namespace ProofLab.Erdos1011N41
open Erdos1011 SimpleGraph

theorem erdos1011_nine_branch_41_actual : Erdos1011.Five.ResidualBranchBound 41 9 := by
  intro H u v hH huv hD hA hB hs
  classical
  by_contra! hb
  have hbad : 311 < edgeCount H := by omega
  obtain ⟨ell,hlo,hhi,hodd,f,hr,hcycle⟩ := Erdos1011.kernel_high_five_spanning_odd_cycle hH.1 huv hs
  obtain ⟨a,ha⟩ := hodd
  have hell : ell = 5 ∨ ell = 7 ∨ ell = 9 := by omega
  have compat := Erdos1011.degreeCompatible_of_degree_sum_max hH huv hD hA hB
  obtain ⟨hAi,hBi,hcompat,hsurEq⟩ := Erdos1011.Extension.pulled_support_data H hH.1.1 f hr compat
  have hcovA := erdos1011_pulledA_coverage hH huv f hr
  have hcovB := erdos1011_actual_pulledB_coverage hH huv f hr
  obtain ⟨hrichA,hrichB⟩ := erdos1011_actual_pulled_rich hH huv f hr
  have heq := erdos1011_actual_comap_card_eq_induce_card f hr
  have hcaps : (H.comap f).edgeFinset.card ≤ 15 →
      supportSurplus (kernelPullSupportFamilyEmbedding f (supportFamilyA H u v)) (kernelPullSupportFamilyEmbedding f (supportFamilyB H u v)) ≤ 41 →
      (erdos1011EncodeFamily 9 (kernelPullSupportFamilyEmbedding f (supportFamilyA H u v))).card ≤ 15 ∧
      (erdos1011EncodeFamily 9 (kernelPullSupportFamilyEmbedding f (supportFamilyB H u v))).card ≤ 15 := by
    intro he hq
    exact structured_actual_caps_s9_41 hH huv hA hB hs hbad (by omega) (by omega) f
  have hsum := erdos1011_nine_labelled_le_55_actual hell
    (hH.1.1.comap (SimpleGraph.Embedding.comap f H).isContained)
    (fun x y h => hcycle h) hAi hBi hcompat hcaps hcovA hcovB hrichA hrichB
  have bound := Erdos1011.upper_of_residual_terms hH huv hA hB
    (e := (H.induce (residualFinset H u v : Set (Fin 41))).edgeFinset.card)
    (q := 55 - (H.induce (residualFinset H u v : Set (Fin 41))).edgeFinset.card)
    le_rfl (by rw [hsurEq]; omega)
  rw [hs] at bound
  omega

#print axioms erdos1011_nine_branch_41_actual
end ProofLab.Erdos1011N41
