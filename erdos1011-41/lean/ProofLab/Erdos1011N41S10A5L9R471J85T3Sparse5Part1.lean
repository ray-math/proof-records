import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_part4 : List Erdos1011Row := [⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_part4_eq : erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_part4 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 471 85 3) [1036, 1038, 1040] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_part4, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l9_R471J85t3_sparse5_part4_sub
end ProofLab.Erdos1011N41
