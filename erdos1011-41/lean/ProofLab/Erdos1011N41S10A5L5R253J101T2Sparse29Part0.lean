import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int)), (45, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(14, (1 : Int)), (16, (1 : Int)), (46, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part0_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part0 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [0, 36, 49, 50, 64, 85, 86, 180, 190, 211, 221, 243] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part0, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part1 : List Erdos1011Row := [⟨[(3, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (233, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (233, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (248, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part1_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part1 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [254, 272, 294, 295, 299, 314, 320, 333, 336, 340, 342, 344] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part1, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part2 : List Erdos1011Row := [⟨[(57, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (293, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (297, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (297, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part2_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part2 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [347, 358, 360, 369, 372, 377, 390, 393, 397, 401, 415, 417] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part2, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part3 : List Erdos1011Row := [⟨[(27, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (325, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part3_eq : erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part3 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 2) [426, 437, 459, 465, 472, 474, 500, 501, 503, 517, 543, 544] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part3, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part0_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part1_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part2_sub
#print axioms erdos1011LP_n41_s10a5l5_R253J101t2_sparse29_part3_sub
end ProofLab.Erdos1011N41
