import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R1013J405t3_sparse11_part0 : List Erdos1011Row := [⟨[(492, (1 : Int)), (37, (-1 : Int)), (38, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R1013J405t3_sparse11_part0_eq : erdos1011LP_n41_s10a5l7_R1013J405t3_sparse11_part0 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 1013 405 3) [452, 460, 461, 467, 468, 1613] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R1013J405t3_sparse11_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R1013J405t3_sparse11_part0, r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R1013J405t3_sparse11_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a5l7_R1013J405t3_sparse11 : List Erdos1011Row := erdos1011LP_n41_s10a5l7_R1013J405t3_sparse11_part0
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R1013J405t3_sparse11_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R1013J405t3_sparse11, r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 := by
  intro r hr
  change r ∈ erdos1011LP_n41_s10a5l7_R1013J405t3_sparse11_part0 at hr
  exact erdos1011LP_n41_s10a5l7_R1013J405t3_sparse11_part0_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R1013J405t3_sparse11_subset
end ProofLab.Erdos1011N41
