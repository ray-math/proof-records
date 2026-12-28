import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse68_part4 : List Erdos1011Row := [⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse68_part4_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse68_part4 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [2386, 2387, 2388, 2389] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse68_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse68_part4, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse68_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse68_part4_sub
end ProofLab.Erdos1011N41
