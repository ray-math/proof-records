import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (24, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(16, (1 : Int)), (17, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (36, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part0_eq : erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part0 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 247 149 3) [0, 3, 5, 36, 37, 39, 49, 58, 64, 66, 85, 87] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part0, r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part1 : List Erdos1011Row := [⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (184, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part1_eq : erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part1 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 247 149 3) [100, 110, 121, 122, 123, 159, 185, 201, 215, 237, 252, 259] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part1, r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part2 : List Erdos1011Row := [⟨[(37, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part2_eq : erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part2 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 247 149 3) [266, 272, 280, 285, 287, 292, 294, 306, 321, 326, 335, 373] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part2, r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part3 : List Erdos1011Row := [⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part3_eq : erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part3 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 247 149 3) [375, 399, 414, 422, 453, 478, 498, 500, 515, 540, 547, 551] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part3, r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part0_sub
#print axioms erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part1_sub
#print axioms erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part2_sub
#print axioms erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse13_part3_sub
end ProofLab.Erdos1011N41
