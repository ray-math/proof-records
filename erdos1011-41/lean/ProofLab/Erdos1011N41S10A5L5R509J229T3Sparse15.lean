import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse15_part0 : List Erdos1011Row := [⟨[(548, (1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse15_part0_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse15_part0 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [914, 948, 949, 977, 978, 2392] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse15_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse15_part0, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse15_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse15 : List Erdos1011Row := erdos1011LP_n41_s10a5l5_R509J229t3_sparse15_part0
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse15_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse15, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  change r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse15_part0 at hr
  exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse15_part0_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R509J229t3_sparse15_subset
end ProofLab.Erdos1011N41
