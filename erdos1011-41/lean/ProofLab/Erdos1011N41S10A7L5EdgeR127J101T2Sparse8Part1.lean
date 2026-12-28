import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part4 : List Erdos1011Row := [⟨[(758, (1 : Int)), (14, (-1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (47, (-1 : Int)), (49, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part4_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part4 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [1412, 1413, 1414, 1415, 1416, 1417, 1663, 1763, 1778, 1780, 1796, 1797] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part4, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part5 : List Erdos1011Row := [⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part5_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part5 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [1800, 1802, 1803, 1804, 2050, 2155, 2156, 2181, 2182, 2199, 2209, 2210] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part5, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part6 : List Erdos1011Row := [⟨[(47, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1097, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(486, (2 : Int)), (492, (2 : Int)), (500, (2 : Int)), (585, (2 : Int)), (742, (2 : Int)), (748, (2 : Int)), (756, (2 : Int)), (841, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (884, (2 : Int)), (969, (2 : Int)), (998, (4 : Int)), (1004, (4 : Int)), (1006, (2 : Int)), (1012, (4 : Int)), (1014, (2 : Int)), (1033, (2 : Int)), (1065, (2 : Int)), (1093, (2 : Int)), (1096, (2 : Int)), (1097, (4 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (4 : Int)⟩,
    ⟨[(486, (1 : Int)), (492, (1 : Int)), (500, (1 : Int)), (585, (2 : Int)), (742, (1 : Int)), (748, (1 : Int)), (756, (1 : Int)), (841, (2 : Int)), (870, (1 : Int)), (876, (1 : Int)), (884, (1 : Int)), (969, (2 : Int)), (998, (3 : Int)), (1004, (3 : Int)), (1012, (3 : Int)), (1033, (2 : Int)), (1065, (2 : Int)), (1093, (2 : Int)), (1096, (2 : Int)), (1097, (4 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part6_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part6 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [2220, 2286, 2426, 2428, 2536, 2569, 2591, 2816, 2837, 2954, 2955, 2956] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part6, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part7 : List Erdos1011Row := [⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part7_eq : erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part7 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 2) [2957, 2959] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part7, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part4_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part5_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part6_sub
#print axioms erdos1011LP_n41_s10a7l5edge_R127J101t2_sparse8_part7_sub
end ProofLab.Erdos1011N41
