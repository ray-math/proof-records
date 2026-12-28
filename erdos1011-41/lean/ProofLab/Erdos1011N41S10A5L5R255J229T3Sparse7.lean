import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R255J229t3_sparse7_part0 : List Erdos1011Row := [⟨[(550, (1 : Int)), (16, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(580, (1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse7_part0_eq : erdos1011LP_n41_s10a5l5_R255J229t3_sparse7_part0 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 3) [925, 988, 989, 990, 995, 996, 1008, 1033, 1035, 1036, 2390, 2391, 2392] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse7_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R255J229t3_sparse7_part0, r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J229t3_sparse7_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a5l5_R255J229t3_sparse7 : List Erdos1011Row := erdos1011LP_n41_s10a5l5_R255J229t3_sparse7_part0
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R255J229t3_sparse7_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R255J229t3_sparse7, r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 3 := by
  intro r hr
  change r ∈ erdos1011LP_n41_s10a5l5_R255J229t3_sparse7_part0 at hr
  exact erdos1011LP_n41_s10a5l5_R255J229t3_sparse7_part0_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R255J229t3_sparse7_subset
end ProofLab.Erdos1011N41
