import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(8, (1 : Int)), (18, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (8, (1 : Int)), (38, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(6, (1 : Int)), (8, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (38, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(29, (1 : Int)), (39, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (39, (1 : Int)), (69, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(57, (1 : Int)), (58, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (45, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (56, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (16 : Int)⟩,
    ⟨[(14, (1 : Int)), (118, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part0_eq : erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part0 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 495 229 2) [0, 1, 3, 5, 6, 19, 31, 36, 39, 64, 68, 69, 85, 86, 87, 96, 113, 150, 163, 456, 459, 460, 514, 515] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part0, r ∈ erdos1011LPRows 10 5 5 71 21 0 495 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part1 : List Erdos1011Row := [⟨[(46, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (372, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part1_eq : erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part1 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 495 229 2) [519, 546, 549, 1072, 1074, 1075, 1076, 1082, 1090, 1094, 1095, 1096, 1146, 1203, 1247, 1249, 1289, 1290, 1302, 1307, 1354, 1398, 1401, 1440] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part1, r ∈ erdos1011LPRows 10 5 5 71 21 0 495 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part2 : List Erdos1011Row := [⟨[(17, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (868, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(886, (1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part2_eq : erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part2 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 495 229 2) [1441, 1453, 1458, 1459, 1492, 1495, 1534, 1547, 1552, 1553, 1570, 1571, 1587, 1592, 1612, 1615, 1617, 1623, 1639, 1653, 1656, 1657, 1658, 1659] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part2, r ∈ erdos1011LPRows 10 5 5 71 21 0 495 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part3 : List Erdos1011Row := [⟨[(18, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(118, (2 : Int)), (329, (1 : Int)), (344, (1 : Int)), (372, (2 : Int)), (374, (2 : Int)), (614, (2 : Int)), (620, (2 : Int)), (622, (2 : Int)), (630, (4 : Int)), (713, (1 : Int)), (728, (1 : Int)), (777, (1 : Int)), (792, (1 : Int)), (809, (1 : Int)), (824, (1 : Int)), (837, (1 : Int)), (840, (1 : Int)), (852, (1 : Int)), (868, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (878, (2 : Int)), (884, (4 : Int)), (886, (4 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-18 : Int)⟩,
    ⟨[(118, (1 : Int)), (329, (2 : Int)), (344, (2 : Int)), (372, (1 : Int)), (614, (1 : Int)), (620, (1 : Int)), (630, (3 : Int)), (713, (2 : Int)), (728, (2 : Int)), (777, (2 : Int)), (792, (2 : Int)), (809, (2 : Int)), (824, (2 : Int)), (837, (2 : Int)), (840, (2 : Int)), (852, (2 : Int)), (868, (1 : Int)), (884, (3 : Int)), (886, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-16 : Int)⟩,
    ⟨[(118, (1 : Int)), (329, (1 : Int)), (344, (1 : Int)), (372, (1 : Int)), (614, (1 : Int)), (620, (1 : Int)), (630, (3 : Int)), (713, (1 : Int)), (728, (1 : Int)), (777, (1 : Int)), (792, (1 : Int)), (809, (1 : Int)), (824, (1 : Int)), (837, (1 : Int)), (840, (1 : Int)), (852, (1 : Int)), (868, (1 : Int)), (884, (3 : Int)), (886, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-22 : Int)⟩,
    ⟨[(118, (1 : Int)), (372, (1 : Int)), (614, (1 : Int)), (620, (1 : Int)), (630, (3 : Int)), (868, (1 : Int)), (884, (3 : Int)), (886, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-28 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part3_eq : erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part3 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 495 229 2) [1661, 1664, 1668, 1742, 1747, 1764, 1836, 1841, 1847, 1853, 1858, 1920, 1992, 1997, 2009, 2014, 2074, 2076, 2138, 2203, 2223, 2224, 2225, 2384] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part3, r ∈ erdos1011LPRows 10 5 5 71 21 0 495 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part4 : List Erdos1011Row := [⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part4_eq : erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part4 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 495 229 2) [2385, 2386, 2387, 2388, 2389, 2390, 2391, 2392, 2393] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part4, r ∈ erdos1011LPRows 10 5 5 71 21 0 495 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part5 : List Erdos1011Row := [⟨[(1140, (1 : Int)), (1142, (1 : Int)), (1144, (1 : Int)), (1172, (1 : Int)), (1174, (1 : Int)), (1176, (1 : Int)), (1204, (1 : Int)), (1206, (1 : Int)), (1208, (1 : Int)), (1236, (1 : Int)), (1238, (1 : Int)), (1240, (1 : Int)), (1268, (1 : Int)), (1270, (1 : Int)), (1272, (1 : Int)), (1300, (1 : Int)), (1302, (1 : Int)), (1304, (1 : Int)), (1332, (1 : Int)), (1334, (1 : Int)), (1336, (1 : Int)), (1364, (1 : Int)), (1366, (1 : Int)), (1368, (1 : Int)), (1396, (1 : Int)), (1398, (1 : Int)), (1400, (1 : Int)), (1428, (1 : Int)), (1430, (1 : Int)), (1432, (1 : Int)), (1460, (1 : Int)), (1462, (1 : Int)), (1464, (1 : Int)), (1492, (1 : Int)), (1494, (1 : Int)), (1496, (1 : Int)), (1524, (1 : Int)), (1526, (1 : Int)), (1528, (1 : Int)), (1556, (1 : Int)), (1558, (1 : Int)), (1560, (1 : Int)), (1588, (1 : Int)), (1590, (1 : Int)), (1592, (1 : Int)), (1620, (1 : Int)), (1636, (1 : Int)), (1637, (1 : Int)), (1638, (1 : Int)), (1640, (1 : Int)), (1641, (1 : Int)), (1644, (1 : Int)), (1645, (1 : Int)), (1646, (1 : Int)), (1652, (1 : Int)), (1654, (1 : Int)), (1656, (1 : Int)), (1668, (1 : Int)), (1669, (1 : Int)), (1670, (1 : Int)), (1672, (1 : Int)), (1673, (1 : Int)), (1676, (1 : Int)), (1677, (1 : Int)), (1678, (1 : Int)), (1684, (1 : Int)), (1686, (1 : Int)), (1688, (1 : Int)), (1700, (1 : Int)), (1701, (1 : Int)), (1702, (1 : Int)), (1704, (1 : Int)), (1705, (1 : Int)), (1708, (1 : Int)), (1709, (1 : Int)), (1710, (1 : Int)), (1716, (1 : Int)), (1718, (1 : Int)), (1720, (1 : Int)), (1732, (1 : Int)), (1733, (1 : Int)), (1734, (1 : Int)), (1736, (1 : Int)), (1737, (1 : Int)), (1740, (1 : Int)), (1741, (1 : Int)), (1742, (1 : Int)), (1748, (1 : Int)), (1750, (1 : Int)), (1752, (1 : Int)), (1764, (1 : Int)), (1765, (1 : Int)), (1766, (1 : Int)), (1768, (1 : Int)), (1769, (1 : Int)), (1772, (1 : Int)), (1773, (1 : Int)), (1774, (1 : Int)), (1780, (1 : Int)), (1782, (1 : Int)), (1784, (1 : Int)), (1796, (1 : Int)), (1797, (1 : Int)), (1798, (1 : Int)), (1800, (1 : Int)), (1801, (1 : Int)), (1804, (1 : Int)), (1805, (1 : Int)), (1806, (1 : Int)), (1812, (1 : Int)), (1814, (1 : Int)), (1816, (1 : Int)), (1828, (1 : Int)), (1829, (1 : Int)), (1830, (1 : Int)), (1832, (1 : Int)), (1833, (1 : Int)), (1836, (1 : Int)), (1837, (1 : Int)), (1838, (1 : Int)), (1844, (1 : Int)), (1846, (1 : Int)), (1848, (1 : Int)), (1860, (1 : Int)), (1861, (1 : Int)), (1862, (1 : Int)), (1864, (1 : Int)), (1868, (1 : Int)), (1876, (1 : Int)), (1892, (1 : Int)), (1893, (1 : Int)), (1894, (1 : Int)), (1896, (1 : Int)), (1897, (1 : Int)), (1900, (1 : Int)), (1901, (1 : Int)), (1902, (1 : Int)), (1908, (1 : Int)), (1910, (1 : Int)), (1912, (1 : Int)), (1924, (1 : Int)), (1925, (1 : Int)), (1926, (1 : Int)), (1928, (1 : Int)), (1929, (1 : Int)), (1932, (1 : Int)), (1933, (1 : Int)), (1934, (1 : Int)), (1940, (1 : Int)), (1942, (1 : Int)), (1944, (1 : Int)), (1956, (1 : Int)), (1957, (1 : Int)), (1958, (1 : Int)), (1960, (1 : Int)), (1961, (1 : Int)), (1964, (1 : Int)), (1965, (1 : Int)), (1966, (1 : Int)), (1972, (1 : Int)), (1974, (1 : Int)), (1976, (1 : Int)), (1988, (1 : Int)), (1989, (1 : Int)), (1990, (1 : Int)), (1992, (1 : Int)), (1996, (1 : Int)), (2004, (1 : Int)), (2020, (1 : Int)), (2021, (1 : Int)), (2022, (1 : Int)), (2024, (1 : Int)), (2025, (1 : Int)), (2028, (1 : Int)), (2029, (1 : Int)), (2030, (1 : Int)), (2036, (1 : Int)), (2038, (1 : Int)), (2040, (1 : Int)), (2052, (1 : Int)), (2053, (1 : Int)), (2054, (1 : Int)), (2056, (1 : Int)), (2060, (1 : Int)), (2068, (1 : Int)), (2084, (1 : Int)), (2085, (1 : Int)), (2086, (1 : Int)), (2088, (1 : Int)), (2092, (1 : Int)), (2100, (1 : Int)), (2116, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1686, (1 : Int)), (662, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1718, (1 : Int)), (694, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1750, (1 : Int)), (726, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1782, (1 : Int)), (758, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1814, (1 : Int)), (790, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1846, (1 : Int)), (822, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1912, (1 : Int)), (888, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1940, (1 : Int)), (916, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1942, (1 : Int)), (918, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1944, (1 : Int)), (920, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1972, (1 : Int)), (948, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1974, (1 : Int)), (950, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1976, (1 : Int)), (952, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2004, (1 : Int)), (980, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2036, (1 : Int)), (1012, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2038, (1 : Int)), (1014, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2040, (1 : Int)), (1016, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2068, (1 : Int)), (1044, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2100, (1 : Int)), (1076, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1140, (-1 : Int)), (1142, (-1 : Int)), (1144, (-1 : Int)), (1172, (-1 : Int)), (1174, (-1 : Int)), (1176, (-1 : Int)), (1204, (-1 : Int)), (1206, (-1 : Int)), (1208, (-1 : Int)), (1236, (-1 : Int)), (1238, (-1 : Int)), (1240, (-1 : Int)), (1268, (-1 : Int)), (1270, (-1 : Int)), (1272, (-1 : Int)), (1300, (-1 : Int)), (1302, (-1 : Int)), (1304, (-1 : Int)), (1332, (-1 : Int)), (1334, (-1 : Int)), (1336, (-1 : Int)), (1364, (-1 : Int)), (1366, (-1 : Int)), (1368, (-1 : Int)), (1396, (-1 : Int)), (1398, (-1 : Int)), (1400, (-1 : Int)), (1428, (-1 : Int)), (1430, (-1 : Int)), (1432, (-1 : Int)), (1460, (-1 : Int)), (1462, (-1 : Int)), (1464, (-1 : Int)), (1492, (-1 : Int)), (1494, (-1 : Int)), (1496, (-1 : Int)), (1524, (-1 : Int)), (1526, (-1 : Int)), (1528, (-1 : Int)), (1556, (-1 : Int)), (1558, (-1 : Int)), (1560, (-1 : Int)), (1588, (-1 : Int)), (1590, (-1 : Int)), (1592, (-1 : Int)), (1620, (-1 : Int)), (1652, (-1 : Int)), (1654, (-1 : Int)), (1656, (-1 : Int)), (1684, (-1 : Int)), (1686, (-1 : Int)), (1688, (-1 : Int)), (1716, (-1 : Int)), (1718, (-1 : Int)), (1720, (-1 : Int)), (1748, (-1 : Int)), (1750, (-1 : Int)), (1752, (-1 : Int)), (1780, (-1 : Int)), (1782, (-1 : Int)), (1784, (-1 : Int)), (1812, (-1 : Int)), (1814, (-1 : Int)), (1816, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1876, (-1 : Int)), (1908, (-1 : Int)), (1910, (-1 : Int)), (1912, (-1 : Int)), (1940, (-1 : Int)), (1942, (-1 : Int)), (1944, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (2004, (-1 : Int)), (2036, (-1 : Int)), (2038, (-1 : Int)), (2040, (-1 : Int)), (2068, (-1 : Int)), (2100, (-1 : Int))], none, some (-1 : Int)⟩,
    ⟨[(1636, (-1 : Int)), (1637, (-1 : Int)), (1638, (-1 : Int)), (1640, (-1 : Int)), (1641, (-1 : Int)), (1644, (-1 : Int)), (1645, (-1 : Int)), (1646, (-1 : Int)), (1652, (-1 : Int)), (1654, (-1 : Int)), (1656, (-1 : Int)), (1668, (-1 : Int)), (1669, (-1 : Int)), (1670, (-1 : Int)), (1672, (-1 : Int)), (1673, (-1 : Int)), (1676, (-1 : Int)), (1677, (-1 : Int)), (1678, (-1 : Int)), (1684, (-1 : Int)), (1686, (-1 : Int)), (1688, (-1 : Int)), (1700, (-1 : Int)), (1701, (-1 : Int)), (1702, (-1 : Int)), (1704, (-1 : Int)), (1705, (-1 : Int)), (1708, (-1 : Int)), (1709, (-1 : Int)), (1710, (-1 : Int)), (1716, (-1 : Int)), (1718, (-1 : Int)), (1720, (-1 : Int)), (1732, (-1 : Int)), (1733, (-1 : Int)), (1734, (-1 : Int)), (1736, (-1 : Int)), (1737, (-1 : Int)), (1740, (-1 : Int)), (1741, (-1 : Int)), (1742, (-1 : Int)), (1748, (-1 : Int)), (1750, (-1 : Int)), (1752, (-1 : Int)), (1764, (-1 : Int)), (1765, (-1 : Int)), (1766, (-1 : Int)), (1768, (-1 : Int)), (1769, (-1 : Int)), (1772, (-1 : Int)), (1773, (-1 : Int)), (1774, (-1 : Int)), (1780, (-1 : Int)), (1782, (-1 : Int)), (1784, (-1 : Int)), (1796, (-1 : Int)), (1797, (-1 : Int)), (1798, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1812, (-1 : Int)), (1814, (-1 : Int)), (1816, (-1 : Int)), (1828, (-1 : Int)), (1829, (-1 : Int)), (1830, (-1 : Int)), (1832, (-1 : Int)), (1833, (-1 : Int)), (1836, (-1 : Int)), (1837, (-1 : Int)), (1838, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1860, (-1 : Int)), (1861, (-1 : Int)), (1862, (-1 : Int)), (1864, (-1 : Int)), (1868, (-1 : Int)), (1876, (-1 : Int)), (1892, (-1 : Int)), (1893, (-1 : Int)), (1894, (-1 : Int)), (1896, (-1 : Int)), (1897, (-1 : Int)), (1900, (-1 : Int)), (1901, (-1 : Int)), (1902, (-1 : Int)), (1908, (-1 : Int)), (1910, (-1 : Int)), (1912, (-1 : Int)), (1924, (-1 : Int)), (1925, (-1 : Int)), (1926, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (1940, (-1 : Int)), (1942, (-1 : Int)), (1944, (-1 : Int)), (1956, (-1 : Int)), (1957, (-1 : Int)), (1958, (-1 : Int)), (1960, (-1 : Int)), (1961, (-1 : Int)), (1964, (-1 : Int)), (1965, (-1 : Int)), (1966, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (1988, (-1 : Int)), (1989, (-1 : Int)), (1990, (-1 : Int)), (1992, (-1 : Int)), (1996, (-1 : Int)), (2004, (-1 : Int)), (2020, (-1 : Int)), (2021, (-1 : Int)), (2022, (-1 : Int)), (2024, (-1 : Int)), (2025, (-1 : Int)), (2028, (-1 : Int)), (2029, (-1 : Int)), (2030, (-1 : Int)), (2036, (-1 : Int)), (2038, (-1 : Int)), (2040, (-1 : Int)), (2052, (-1 : Int)), (2053, (-1 : Int)), (2054, (-1 : Int)), (2056, (-1 : Int)), (2060, (-1 : Int)), (2068, (-1 : Int)), (2084, (-1 : Int)), (2085, (-1 : Int)), (2086, (-1 : Int)), (2088, (-1 : Int)), (2092, (-1 : Int)), (2100, (-1 : Int)), (2116, (-1 : Int))], none, some (-1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part5_eq : erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part5 = erdos1011LPSelectRows (coverPreRows 10 5 495 2 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 495)) [0, 67, 78, 89, 100, 111, 122, 140, 149, 150, 151, 160, 161, 162, 168, 177, 178, 179, 185, 191, 193, 194] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part5, r ∈ erdos1011LPRows 10 5 5 71 21 0 495 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part5_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part6 : List Erdos1011Row := [⟨[(1174, (-1 : Int)), (1206, (-1 : Int)), (1238, (-1 : Int)), (1270, (-1 : Int)), (1302, (-1 : Int)), (1334, (-1 : Int)), (1366, (-1 : Int)), (1400, (-1 : Int)), (1428, (-1 : Int)), (1430, (-1 : Int)), (1432, (-1 : Int)), (1460, (-1 : Int)), (1462, (-1 : Int)), (1464, (-1 : Int)), (1492, (-1 : Int)), (1494, (-1 : Int)), (1496, (-1 : Int)), (1524, (-1 : Int)), (1526, (-1 : Int)), (1528, (-1 : Int)), (1556, (-1 : Int)), (1558, (-1 : Int)), (1560, (-1 : Int)), (1588, (-1 : Int)), (1590, (-1 : Int)), (1592, (-1 : Int)), (1620, (-1 : Int)), (1645, (-1 : Int)), (1670, (-1 : Int)), (1676, (-1 : Int)), (1677, (-1 : Int)), (1678, (-1 : Int)), (1686, (-1 : Int)), (1702, (-1 : Int)), (1708, (-1 : Int)), (1709, (-1 : Int)), (1710, (-1 : Int)), (1718, (-1 : Int)), (1734, (-1 : Int)), (1740, (-1 : Int)), (1741, (-1 : Int)), (1742, (-1 : Int)), (1750, (-1 : Int)), (1766, (-1 : Int)), (1772, (-1 : Int)), (1773, (-1 : Int)), (1774, (-1 : Int)), (1782, (-1 : Int)), (1798, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1814, (-1 : Int)), (1830, (-1 : Int)), (1836, (-1 : Int)), (1837, (-1 : Int)), (1838, (-1 : Int)), (1846, (-1 : Int)), (1862, (-1 : Int)), (1868, (-1 : Int)), (1893, (-1 : Int)), (1896, (-1 : Int)), (1897, (-1 : Int)), (1901, (-1 : Int)), (1912, (-1 : Int)), (1924, (-1 : Int)), (1925, (-1 : Int)), (1926, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (1940, (-1 : Int)), (1942, (-1 : Int)), (1944, (-1 : Int)), (1956, (-1 : Int)), (1957, (-1 : Int)), (1958, (-1 : Int)), (1960, (-1 : Int)), (1961, (-1 : Int)), (1964, (-1 : Int)), (1965, (-1 : Int)), (1966, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (1988, (-1 : Int)), (1989, (-1 : Int)), (1990, (-1 : Int)), (1992, (-1 : Int)), (1996, (-1 : Int)), (2004, (-1 : Int)), (2020, (-1 : Int)), (2021, (-1 : Int)), (2022, (-1 : Int)), (2024, (-1 : Int)), (2025, (-1 : Int)), (2028, (-1 : Int)), (2029, (-1 : Int)), (2030, (-1 : Int)), (2036, (-1 : Int)), (2038, (-1 : Int)), (2040, (-1 : Int)), (2052, (-1 : Int)), (2053, (-1 : Int)), (2054, (-1 : Int)), (2056, (-1 : Int)), (2060, (-1 : Int)), (2068, (-1 : Int)), (2084, (-1 : Int)), (2085, (-1 : Int)), (2086, (-1 : Int)), (2088, (-1 : Int)), (2092, (-1 : Int)), (2100, (-1 : Int)), (2116, (-1 : Int)), (2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (38, (-1 : Int)), (49, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (67, (-1 : Int))], none, some (-1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part6, r ∈ erdos1011LPRows 10 5 5 71 21 0 495 229 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part6,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 1, 2, 0, 0, 0, 1, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a5l5_R495J229t2_sparse1 : List Erdos1011Row := (erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part0 ++ (erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part1 ++ (erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part2 ++ (erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part3 ++ (erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part4 ++ (erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part5 ++ erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part6))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R495J229t2_sparse1, r ∈ erdos1011LPRows 10 5 5 71 21 0 495 229 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part0 ++ (erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part1 ++ (erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part2 ++ (erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part3 ++ (erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part4 ++ (erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part5 ++ erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part6)))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part5_sub r h
  exact erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_part6_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_subset
end ProofLab.Erdos1011N41
