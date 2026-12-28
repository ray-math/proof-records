import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(4, (1 : Int)), (14, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(6, (1 : Int)), (16, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (9, (1 : Int)), (39, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(4, (1 : Int)), (7, (1 : Int)), (47, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(5, (1 : Int)), (7, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(6, (1 : Int)), (7, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (24, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(28, (1 : Int)), (38, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(56, (1 : Int)), (57, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (45, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (56, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (16 : Int)⟩,
    ⟨[(2, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part0_eq : erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part0 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 101 2) [0, 1, 2, 3, 4, 5, 20, 23, 27, 30, 36, 37, 38, 39, 40, 64, 67, 68, 85, 86, 87, 110, 150, 243] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part0, r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part1 : List Erdos1011Row := [⟨[(26, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (358, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (364, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (372, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (484, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(620, (1 : Int)), (39, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part1_eq : erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part1 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 101 2) [247, 528, 536, 546, 574, 631, 676, 678, 690, 698, 701, 703, 704, 764, 1071, 1074, 1076, 1081, 1082, 1092, 1118, 1175, 1222, 1238] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part1, r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part2 : List Erdos1011Row := [⟨[(69, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (740, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(872, (1 : Int)), (28, (-1 : Int)), (29, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part2_eq : erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part2 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 101 2) [1239, 1244, 1249, 1310, 1623, 1624, 1625, 1626, 1633, 1638, 1639, 1640, 1653, 1656, 1657, 1658, 1660, 1680, 1693, 1702, 1706, 1774, 1787, 1795] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part2, r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part3 : List Erdos1011Row := [⟨[(9, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(358, (1 : Int)), (364, (1 : Int)), (372, (1 : Int)), (457, (2 : Int)), (484, (1 : Int)), (614, (1 : Int)), (620, (1 : Int)), (628, (1 : Int)), (713, (2 : Int)), (740, (1 : Int)), (870, (3 : Int)), (876, (3 : Int)), (878, (2 : Int)), (884, (3 : Int)), (886, (2 : Int)), (905, (2 : Int)), (937, (2 : Int)), (965, (2 : Int)), (968, (2 : Int)), (996, (3 : Int)), (998, (2 : Int)), (1004, (2 : Int)), (1006, (1 : Int)), (1012, (2 : Int)), (1014, (1 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-12 : Int)⟩,
    ⟨[(201, (2 : Int)), (393, (2 : Int)), (425, (2 : Int)), (453, (2 : Int)), (456, (2 : Int)), (457, (4 : Int)), (649, (2 : Int)), (681, (2 : Int)), (709, (2 : Int)), (712, (2 : Int)), (713, (4 : Int)), (870, (2 : Int)), (873, (2 : Int)), (876, (2 : Int)), (884, (2 : Int)), (901, (2 : Int)), (904, (2 : Int)), (905, (4 : Int)), (933, (2 : Int)), (936, (2 : Int)), (937, (4 : Int)), (964, (2 : Int)), (965, (4 : Int)), (968, (4 : Int)), (996, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (14 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part3_eq : erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part3 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 101 2) [1796, 1801, 1863, 1865, 1866, 1872, 1877, 1893, 1897, 1898, 1924, 1925, 1926, 1935, 1937, 1938, 1940, 1962, 1984, 1989, 1996, 2000, 2223, 2242] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part3, r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part4 : List Erdos1011Row := [⟨[(201, (1 : Int)), (393, (1 : Int)), (425, (1 : Int)), (453, (1 : Int)), (456, (1 : Int)), (457, (3 : Int)), (649, (1 : Int)), (681, (1 : Int)), (709, (1 : Int)), (712, (1 : Int)), (713, (3 : Int)), (870, (2 : Int)), (873, (1 : Int)), (876, (2 : Int)), (884, (2 : Int)), (901, (1 : Int)), (904, (1 : Int)), (905, (3 : Int)), (933, (1 : Int)), (936, (1 : Int)), (937, (3 : Int)), (964, (1 : Int)), (965, (3 : Int)), (968, (3 : Int)), (996, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-3 : Int)⟩,
    ⟨[(457, (1 : Int)), (713, (1 : Int)), (870, (2 : Int)), (876, (2 : Int)), (884, (2 : Int)), (905, (1 : Int)), (937, (1 : Int)), (965, (1 : Int)), (968, (1 : Int)), (996, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-22 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part4_eq : erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part4 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 101 2) [2243, 2245, 2384, 2385, 2386, 2387, 2388, 2389] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part4, r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a5l5_R255J101t2_sparse12 : List Erdos1011Row := (erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part0 ++ (erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part1 ++ (erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part2 ++ (erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part3 ++ erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part4))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R255J101t2_sparse12, r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part0 ++ (erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part1 ++ (erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part2 ++ (erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part3 ++ erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part4)))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part3_sub r h
  exact erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_part4_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R255J101t2_sparse12_subset
end ProofLab.Erdos1011N41
