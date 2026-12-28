import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse13_part8 : List Erdos1011Row := [⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse13_part8_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse13_part8 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [2957, 2959] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse13_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse13_part8, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse13_part8_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse13_part8_sub
end ProofLab.Erdos1011N41
