import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R239J229t2_sparse2_part0 : List Erdos1011Row := [⟨[(684, (1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(756, (1 : Int)), (47, (-1 : Int)), (49, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R239J229t2_sparse2_part0_eq : erdos1011LP_n41_s10a6l5star_R239J229t2_sparse2_part0 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 239 229 2) [1249, 1418, 1597, 1598, 1601, 1682, 1684, 1689] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R239J229t2_sparse2_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R239J229t2_sparse2_part0, r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R239J229t2_sparse2_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a6l5star_R239J229t2_sparse2 : List Erdos1011Row := erdos1011LP_n41_s10a6l5star_R239J229t2_sparse2_part0
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R239J229t2_sparse2_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R239J229t2_sparse2, r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2 := by
  intro r hr
  change r ∈ erdos1011LP_n41_s10a6l5star_R239J229t2_sparse2_part0 at hr
  exact erdos1011LP_n41_s10a6l5star_R239J229t2_sparse2_part0_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R239J229t2_sparse2_subset
end ProofLab.Erdos1011N41
