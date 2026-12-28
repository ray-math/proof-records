import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse21_part4 : List Erdos1011Row := [⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse21_part4_eq : erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse21_part4 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 247 149 3) [1716, 1718] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse21_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse21_part4, r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse21_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse21_part4_sub
end ProofLab.Erdos1011N41
