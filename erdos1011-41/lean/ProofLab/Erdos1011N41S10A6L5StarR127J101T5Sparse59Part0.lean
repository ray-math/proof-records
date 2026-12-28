import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse59_part0 : List Erdos1011Row := [⟨[(59, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(772, (1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse59_part0_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse59_part0 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [1191, 1436, 1451, 1453, 1498, 1500] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse59_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse59_part0, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse59_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse59_part0_sub
end ProofLab.Erdos1011N41
