import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R239J101t2_sparse4_part0 : List Erdos1011Row := [⟨[(580, (1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse4_part0_eq : erdos1011LP_n41_s10a5l5_R239J101t2_sparse4_part0 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 239 101 2) [1008, 1021, 1022, 1023, 1024, 1025, 1043, 1044, 1045, 1046, 1047, 2388] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse4_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R239J101t2_sparse4_part0, r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t2_sparse4_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a5l5_R239J101t2_sparse4 : List Erdos1011Row := erdos1011LP_n41_s10a5l5_R239J101t2_sparse4_part0
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse4_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R239J101t2_sparse4, r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 := by
  intro r hr
  change r ∈ erdos1011LP_n41_s10a5l5_R239J101t2_sparse4_part0 at hr
  exact erdos1011LP_n41_s10a5l5_R239J101t2_sparse4_part0_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R239J101t2_sparse4_subset
end ProofLab.Erdos1011N41
