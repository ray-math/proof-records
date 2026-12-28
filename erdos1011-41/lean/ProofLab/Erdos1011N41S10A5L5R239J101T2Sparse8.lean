import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (7, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(6, (1 : Int)), (7, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(56, (1 : Int)), (57, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int)), (201, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (216, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (216, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part0_eq : erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part0 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 239 101 2) [0, 1, 3, 5, 27, 30, 36, 38, 39, 64, 67, 85, 86, 110, 185, 216, 248, 262, 282, 283, 300, 340, 347, 354] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part0, r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part1 : List Erdos1011Row := [⟨[(67, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (332, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (334, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (408, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (425, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (440, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (453, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (456, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part1_eq : erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part1 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 239 101 2) [397, 404, 411, 471, 477, 493, 538, 548, 549, 550, 574, 577, 581, 589, 608, 629, 634, 638, 646, 668, 676, 692, 698, 701] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part1, r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part2 : List Erdos1011Row := [⟨[(68, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part2_eq : erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part2 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 239 101 2) [704, 707, 713, 725, 740, 756, 761, 790, 805, 860, 871, 882, 954, 960, 976, 1054, 1072, 1075, 1076, 1084, 1094, 1120, 1123, 1127] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part2, r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part3 : List Erdos1011Row := [⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (709, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (712, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (716, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part3_eq : erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part3 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 239 101 2) [1135, 1154, 1177, 1180, 1184, 1192, 1211, 1225, 1236, 1247, 1249, 1250, 1253, 1259, 1272, 1285, 1302, 1307, 1336, 1350, 1351, 1406, 1412, 1428] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part3, r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part4 : List Erdos1011Row := [⟨[(67, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (844, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (888, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (916, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part4_eq : erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part4 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 239 101 2) [1500, 1506, 1522, 1602, 1623, 1625, 1635, 1638, 1642, 1661, 1662, 1663, 1664, 1669, 1682, 1694, 1701, 1705, 1710, 1717, 1729, 1743, 1747, 1759] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part4, r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part5 : List Erdos1011Row := [⟨[(29, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (933, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (936, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (948, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (964, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (972, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part5_eq : erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part5 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 239 101 2) [1760, 1776, 1788, 1799, 1800, 1801, 1804, 1811, 1823, 1837, 1841, 1854, 1858, 1865, 1871, 1874, 1875, 1894, 1899, 1903, 1918, 1919, 1921, 1925] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part5, r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part6 : List Erdos1011Row := [⟨[(89, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(1014, (1 : Int)), (14, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(201, (2 : Int)), (216, (2 : Int)), (374, (2 : Int)), (393, (2 : Int)), (408, (2 : Int)), (425, (2 : Int)), (440, (2 : Int)), (453, (2 : Int)), (456, (2 : Int)), (457, (4 : Int)), (468, (2 : Int)), (472, (4 : Int)), (500, (2 : Int)), (630, (2 : Int)), (649, (2 : Int)), (664, (2 : Int)), (681, (2 : Int)), (696, (2 : Int)), (709, (2 : Int)), (712, (2 : Int)), (713, (4 : Int)), (724, (2 : Int)), (728, (4 : Int)), (756, (2 : Int)), (870, (2 : Int)), (873, (2 : Int)), (876, (2 : Int)), (886, (4 : Int)), (888, (2 : Int)), (901, (2 : Int)), (904, (2 : Int)), (905, (4 : Int)), (916, (2 : Int)), (920, (4 : Int)), (933, (2 : Int)), (936, (2 : Int)), (937, (4 : Int)), (948, (2 : Int)), (952, (4 : Int)), (964, (2 : Int)), (965, (4 : Int)), (968, (4 : Int)), (980, (4 : Int)), (996, (2 : Int)), (1012, (4 : Int)), (1014, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (54 : Int)⟩,
    ⟨[(374, (2 : Int)), (457, (2 : Int)), (472, (2 : Int)), (500, (2 : Int)), (630, (2 : Int)), (713, (2 : Int)), (728, (2 : Int)), (756, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (886, (4 : Int)), (905, (2 : Int)), (920, (2 : Int)), (937, (2 : Int)), (952, (2 : Int)), (965, (2 : Int)), (968, (2 : Int)), (980, (2 : Int)), (996, (2 : Int)), (1012, (4 : Int)), (1014, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-10 : Int)⟩,
    ⟨[(374, (2 : Int)), (457, (1 : Int)), (472, (1 : Int)), (500, (2 : Int)), (630, (2 : Int)), (713, (1 : Int)), (728, (1 : Int)), (756, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (886, (4 : Int)), (905, (1 : Int)), (920, (1 : Int)), (937, (1 : Int)), (952, (1 : Int)), (965, (1 : Int)), (968, (1 : Int)), (980, (1 : Int)), (996, (2 : Int)), (1012, (4 : Int)), (1014, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-17 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part6_eq : erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part6 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 239 101 2) [1926, 1960, 1962, 1965, 1968, 1989, 1990, 1992, 1995, 1997, 2008, 2062, 2073, 2124, 2135, 2242, 2244, 2245, 2384, 2385, 2386, 2387, 2388, 2389] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part6, r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part7 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (14, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (56, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (142, (1 : Int)), (174, (1 : Int)), (206, (1 : Int)), (237, (1 : Int)), (268, (1 : Int)), (269, (1 : Int)), (270, (1 : Int)), (300, (1 : Int)), (301, (1 : Int)), (302, (1 : Int)), (332, (1 : Int)), (333, (1 : Int)), (334, (1 : Int)), (365, (1 : Int)), (396, (1 : Int)), (397, (1 : Int)), (398, (1 : Int)), (428, (1 : Int)), (429, (1 : Int)), (430, (1 : Int)), (460, (1 : Int)), (461, (1 : Int)), (462, (1 : Int)), (493, (1 : Int)), (524, (1 : Int)), (525, (1 : Int)), (526, (1 : Int)), (556, (1 : Int)), (557, (1 : Int)), (558, (1 : Int)), (588, (1 : Int)), (621, (1 : Int)), (652, (1 : Int)), (653, (1 : Int)), (654, (1 : Int)), (684, (1 : Int)), (685, (1 : Int)), (686, (1 : Int)), (716, (1 : Int)), (717, (1 : Int)), (718, (1 : Int)), (749, (1 : Int)), (780, (1 : Int)), (781, (1 : Int)), (782, (1 : Int)), (812, (1 : Int)), (813, (1 : Int)), (814, (1 : Int)), (844, (1 : Int)), (877, (1 : Int)), (908, (1 : Int)), (909, (1 : Int)), (910, (1 : Int)), (940, (1 : Int)), (941, (1 : Int)), (942, (1 : Int)), (972, (1 : Int)), (1005, (1 : Int)), (1036, (1 : Int)), (1068, (1 : Int))], none, some (59 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part7, r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part7,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 2, 1, 0, 0, 1, 1, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part8 : List Erdos1011Row := [⟨[(1140, (1 : Int)), (1142, (1 : Int)), (1144, (1 : Int)), (1172, (1 : Int)), (1174, (1 : Int)), (1176, (1 : Int)), (1204, (1 : Int)), (1206, (1 : Int)), (1208, (1 : Int)), (1236, (1 : Int)), (1238, (1 : Int)), (1240, (1 : Int)), (1268, (1 : Int)), (1270, (1 : Int)), (1272, (1 : Int)), (1300, (1 : Int)), (1302, (1 : Int)), (1304, (1 : Int)), (1332, (1 : Int)), (1334, (1 : Int)), (1336, (1 : Int)), (1364, (1 : Int)), (1366, (1 : Int)), (1368, (1 : Int)), (1380, (1 : Int)), (1381, (1 : Int)), (1382, (1 : Int)), (1384, (1 : Int)), (1385, (1 : Int)), (1388, (1 : Int)), (1389, (1 : Int)), (1390, (1 : Int)), (1396, (1 : Int)), (1398, (1 : Int)), (1400, (1 : Int)), (1412, (1 : Int)), (1413, (1 : Int)), (1414, (1 : Int)), (1416, (1 : Int)), (1417, (1 : Int)), (1420, (1 : Int)), (1421, (1 : Int)), (1422, (1 : Int)), (1428, (1 : Int)), (1430, (1 : Int)), (1432, (1 : Int)), (1444, (1 : Int)), (1445, (1 : Int)), (1446, (1 : Int)), (1448, (1 : Int)), (1449, (1 : Int)), (1452, (1 : Int)), (1453, (1 : Int)), (1454, (1 : Int)), (1460, (1 : Int)), (1462, (1 : Int)), (1464, (1 : Int)), (1476, (1 : Int)), (1477, (1 : Int)), (1478, (1 : Int)), (1480, (1 : Int)), (1481, (1 : Int)), (1484, (1 : Int)), (1485, (1 : Int)), (1486, (1 : Int)), (1492, (1 : Int)), (1494, (1 : Int)), (1496, (1 : Int)), (1508, (1 : Int)), (1509, (1 : Int)), (1510, (1 : Int)), (1512, (1 : Int)), (1513, (1 : Int)), (1516, (1 : Int)), (1517, (1 : Int)), (1518, (1 : Int)), (1524, (1 : Int)), (1526, (1 : Int)), (1528, (1 : Int)), (1540, (1 : Int)), (1541, (1 : Int)), (1542, (1 : Int)), (1544, (1 : Int)), (1545, (1 : Int)), (1548, (1 : Int)), (1549, (1 : Int)), (1550, (1 : Int)), (1556, (1 : Int)), (1558, (1 : Int)), (1560, (1 : Int)), (1572, (1 : Int)), (1573, (1 : Int)), (1574, (1 : Int)), (1576, (1 : Int)), (1577, (1 : Int)), (1580, (1 : Int)), (1581, (1 : Int)), (1582, (1 : Int)), (1588, (1 : Int)), (1590, (1 : Int)), (1592, (1 : Int)), (1604, (1 : Int)), (1605, (1 : Int)), (1606, (1 : Int)), (1608, (1 : Int)), (1612, (1 : Int)), (1620, (1 : Int)), (1636, (1 : Int)), (1637, (1 : Int)), (1638, (1 : Int)), (1640, (1 : Int)), (1641, (1 : Int)), (1644, (1 : Int)), (1645, (1 : Int)), (1646, (1 : Int)), (1652, (1 : Int)), (1654, (1 : Int)), (1656, (1 : Int)), (1668, (1 : Int)), (1669, (1 : Int)), (1670, (1 : Int)), (1672, (1 : Int)), (1673, (1 : Int)), (1676, (1 : Int)), (1677, (1 : Int)), (1678, (1 : Int)), (1684, (1 : Int)), (1686, (1 : Int)), (1688, (1 : Int)), (1700, (1 : Int)), (1701, (1 : Int)), (1702, (1 : Int)), (1704, (1 : Int)), (1705, (1 : Int)), (1708, (1 : Int)), (1709, (1 : Int)), (1710, (1 : Int)), (1716, (1 : Int)), (1718, (1 : Int)), (1720, (1 : Int)), (1732, (1 : Int)), (1733, (1 : Int)), (1734, (1 : Int)), (1736, (1 : Int)), (1737, (1 : Int)), (1740, (1 : Int)), (1741, (1 : Int)), (1742, (1 : Int)), (1748, (1 : Int)), (1750, (1 : Int)), (1752, (1 : Int)), (1764, (1 : Int)), (1765, (1 : Int)), (1766, (1 : Int)), (1768, (1 : Int)), (1769, (1 : Int)), (1772, (1 : Int)), (1773, (1 : Int)), (1774, (1 : Int)), (1780, (1 : Int)), (1782, (1 : Int)), (1784, (1 : Int)), (1796, (1 : Int)), (1797, (1 : Int)), (1798, (1 : Int)), (1800, (1 : Int)), (1801, (1 : Int)), (1804, (1 : Int)), (1805, (1 : Int)), (1806, (1 : Int)), (1812, (1 : Int)), (1814, (1 : Int)), (1816, (1 : Int)), (1828, (1 : Int)), (1829, (1 : Int)), (1830, (1 : Int)), (1832, (1 : Int)), (1833, (1 : Int)), (1836, (1 : Int)), (1837, (1 : Int)), (1838, (1 : Int)), (1844, (1 : Int)), (1846, (1 : Int)), (1848, (1 : Int)), (1860, (1 : Int)), (1861, (1 : Int)), (1862, (1 : Int)), (1864, (1 : Int)), (1868, (1 : Int)), (1876, (1 : Int)), (1892, (1 : Int)), (1893, (1 : Int)), (1894, (1 : Int)), (1896, (1 : Int)), (1897, (1 : Int)), (1900, (1 : Int)), (1901, (1 : Int)), (1902, (1 : Int)), (1908, (1 : Int)), (1910, (1 : Int)), (1912, (1 : Int)), (1924, (1 : Int)), (1925, (1 : Int)), (1926, (1 : Int)), (1928, (1 : Int)), (1929, (1 : Int)), (1932, (1 : Int)), (1933, (1 : Int)), (1934, (1 : Int)), (1940, (1 : Int)), (1942, (1 : Int)), (1944, (1 : Int)), (1956, (1 : Int)), (1957, (1 : Int)), (1958, (1 : Int)), (1960, (1 : Int)), (1961, (1 : Int)), (1964, (1 : Int)), (1965, (1 : Int)), (1966, (1 : Int)), (1972, (1 : Int)), (1974, (1 : Int)), (1976, (1 : Int)), (1988, (1 : Int)), (1989, (1 : Int)), (1990, (1 : Int)), (1992, (1 : Int)), (1996, (1 : Int)), (2004, (1 : Int)), (2020, (1 : Int)), (2021, (1 : Int)), (2022, (1 : Int)), (2024, (1 : Int)), (2025, (1 : Int)), (2028, (1 : Int)), (2029, (1 : Int)), (2030, (1 : Int)), (2036, (1 : Int)), (2038, (1 : Int)), (2040, (1 : Int)), (2052, (1 : Int)), (2053, (1 : Int)), (2054, (1 : Int)), (2056, (1 : Int)), (2060, (1 : Int)), (2068, (1 : Int)), (2084, (1 : Int)), (2085, (1 : Int)), (2086, (1 : Int)), (2088, (1 : Int)), (2092, (1 : Int)), (2100, (1 : Int)), (2116, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1942, (1 : Int)), (918, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1974, (1 : Int)), (950, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2040, (1 : Int)), (1016, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2068, (1 : Int)), (1044, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2100, (1 : Int)), (1076, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1140, (-1 : Int)), (1142, (-1 : Int)), (1144, (-1 : Int)), (1172, (-1 : Int)), (1174, (-1 : Int)), (1176, (-1 : Int)), (1204, (-1 : Int)), (1206, (-1 : Int)), (1208, (-1 : Int)), (1236, (-1 : Int)), (1238, (-1 : Int)), (1240, (-1 : Int)), (1268, (-1 : Int)), (1270, (-1 : Int)), (1272, (-1 : Int)), (1300, (-1 : Int)), (1302, (-1 : Int)), (1304, (-1 : Int)), (1332, (-1 : Int)), (1334, (-1 : Int)), (1336, (-1 : Int)), (1364, (-1 : Int)), (1366, (-1 : Int)), (1368, (-1 : Int)), (1396, (-1 : Int)), (1398, (-1 : Int)), (1400, (-1 : Int)), (1428, (-1 : Int)), (1430, (-1 : Int)), (1432, (-1 : Int)), (1460, (-1 : Int)), (1462, (-1 : Int)), (1464, (-1 : Int)), (1492, (-1 : Int)), (1494, (-1 : Int)), (1496, (-1 : Int)), (1524, (-1 : Int)), (1526, (-1 : Int)), (1528, (-1 : Int)), (1556, (-1 : Int)), (1558, (-1 : Int)), (1560, (-1 : Int)), (1588, (-1 : Int)), (1590, (-1 : Int)), (1592, (-1 : Int)), (1620, (-1 : Int)), (1652, (-1 : Int)), (1654, (-1 : Int)), (1656, (-1 : Int)), (1684, (-1 : Int)), (1686, (-1 : Int)), (1688, (-1 : Int)), (1716, (-1 : Int)), (1718, (-1 : Int)), (1720, (-1 : Int)), (1748, (-1 : Int)), (1750, (-1 : Int)), (1752, (-1 : Int)), (1780, (-1 : Int)), (1782, (-1 : Int)), (1784, (-1 : Int)), (1812, (-1 : Int)), (1814, (-1 : Int)), (1816, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1876, (-1 : Int)), (1908, (-1 : Int)), (1910, (-1 : Int)), (1912, (-1 : Int)), (1940, (-1 : Int)), (1942, (-1 : Int)), (1944, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (2004, (-1 : Int)), (2036, (-1 : Int)), (2038, (-1 : Int)), (2040, (-1 : Int)), (2068, (-1 : Int)), (2100, (-1 : Int))], none, some (-1 : Int)⟩,
    ⟨[(1380, (-1 : Int)), (1381, (-1 : Int)), (1382, (-1 : Int)), (1384, (-1 : Int)), (1385, (-1 : Int)), (1388, (-1 : Int)), (1389, (-1 : Int)), (1390, (-1 : Int)), (1396, (-1 : Int)), (1398, (-1 : Int)), (1400, (-1 : Int)), (1412, (-1 : Int)), (1413, (-1 : Int)), (1414, (-1 : Int)), (1416, (-1 : Int)), (1417, (-1 : Int)), (1420, (-1 : Int)), (1421, (-1 : Int)), (1422, (-1 : Int)), (1428, (-1 : Int)), (1430, (-1 : Int)), (1432, (-1 : Int)), (1444, (-1 : Int)), (1445, (-1 : Int)), (1446, (-1 : Int)), (1448, (-1 : Int)), (1449, (-1 : Int)), (1452, (-1 : Int)), (1453, (-1 : Int)), (1454, (-1 : Int)), (1460, (-1 : Int)), (1462, (-1 : Int)), (1464, (-1 : Int)), (1476, (-1 : Int)), (1477, (-1 : Int)), (1478, (-1 : Int)), (1480, (-1 : Int)), (1481, (-1 : Int)), (1484, (-1 : Int)), (1485, (-1 : Int)), (1486, (-1 : Int)), (1492, (-1 : Int)), (1494, (-1 : Int)), (1496, (-1 : Int)), (1508, (-1 : Int)), (1509, (-1 : Int)), (1510, (-1 : Int)), (1512, (-1 : Int)), (1513, (-1 : Int)), (1516, (-1 : Int)), (1517, (-1 : Int)), (1518, (-1 : Int)), (1524, (-1 : Int)), (1526, (-1 : Int)), (1528, (-1 : Int)), (1540, (-1 : Int)), (1541, (-1 : Int)), (1542, (-1 : Int)), (1544, (-1 : Int)), (1545, (-1 : Int)), (1548, (-1 : Int)), (1549, (-1 : Int)), (1550, (-1 : Int)), (1556, (-1 : Int)), (1558, (-1 : Int)), (1560, (-1 : Int)), (1572, (-1 : Int)), (1573, (-1 : Int)), (1574, (-1 : Int)), (1576, (-1 : Int)), (1577, (-1 : Int)), (1580, (-1 : Int)), (1581, (-1 : Int)), (1582, (-1 : Int)), (1588, (-1 : Int)), (1590, (-1 : Int)), (1592, (-1 : Int)), (1604, (-1 : Int)), (1605, (-1 : Int)), (1606, (-1 : Int)), (1608, (-1 : Int)), (1612, (-1 : Int)), (1620, (-1 : Int)), (1892, (-1 : Int)), (1893, (-1 : Int)), (1894, (-1 : Int)), (1896, (-1 : Int)), (1897, (-1 : Int)), (1900, (-1 : Int)), (1901, (-1 : Int)), (1902, (-1 : Int)), (1908, (-1 : Int)), (1910, (-1 : Int)), (1912, (-1 : Int)), (1924, (-1 : Int)), (1925, (-1 : Int)), (1926, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (1940, (-1 : Int)), (1942, (-1 : Int)), (1944, (-1 : Int)), (1956, (-1 : Int)), (1957, (-1 : Int)), (1958, (-1 : Int)), (1960, (-1 : Int)), (1961, (-1 : Int)), (1964, (-1 : Int)), (1965, (-1 : Int)), (1966, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (1988, (-1 : Int)), (1989, (-1 : Int)), (1990, (-1 : Int)), (1992, (-1 : Int)), (1996, (-1 : Int)), (2004, (-1 : Int)), (2020, (-1 : Int)), (2021, (-1 : Int)), (2022, (-1 : Int)), (2024, (-1 : Int)), (2025, (-1 : Int)), (2028, (-1 : Int)), (2029, (-1 : Int)), (2030, (-1 : Int)), (2036, (-1 : Int)), (2038, (-1 : Int)), (2040, (-1 : Int)), (2052, (-1 : Int)), (2053, (-1 : Int)), (2054, (-1 : Int)), (2056, (-1 : Int)), (2060, (-1 : Int)), (2068, (-1 : Int)), (2084, (-1 : Int)), (2085, (-1 : Int)), (2086, (-1 : Int)), (2088, (-1 : Int)), (2092, (-1 : Int)), (2100, (-1 : Int)), (2116, (-1 : Int))], none, some (-1 : Int)⟩,
    ⟨[(1636, (-1 : Int)), (1637, (-1 : Int)), (1638, (-1 : Int)), (1640, (-1 : Int)), (1641, (-1 : Int)), (1644, (-1 : Int)), (1645, (-1 : Int)), (1646, (-1 : Int)), (1652, (-1 : Int)), (1654, (-1 : Int)), (1656, (-1 : Int)), (1668, (-1 : Int)), (1669, (-1 : Int)), (1670, (-1 : Int)), (1672, (-1 : Int)), (1673, (-1 : Int)), (1676, (-1 : Int)), (1677, (-1 : Int)), (1678, (-1 : Int)), (1684, (-1 : Int)), (1686, (-1 : Int)), (1688, (-1 : Int)), (1700, (-1 : Int)), (1701, (-1 : Int)), (1702, (-1 : Int)), (1704, (-1 : Int)), (1705, (-1 : Int)), (1708, (-1 : Int)), (1709, (-1 : Int)), (1710, (-1 : Int)), (1716, (-1 : Int)), (1718, (-1 : Int)), (1720, (-1 : Int)), (1732, (-1 : Int)), (1733, (-1 : Int)), (1734, (-1 : Int)), (1736, (-1 : Int)), (1737, (-1 : Int)), (1740, (-1 : Int)), (1741, (-1 : Int)), (1742, (-1 : Int)), (1748, (-1 : Int)), (1750, (-1 : Int)), (1752, (-1 : Int)), (1764, (-1 : Int)), (1765, (-1 : Int)), (1766, (-1 : Int)), (1768, (-1 : Int)), (1769, (-1 : Int)), (1772, (-1 : Int)), (1773, (-1 : Int)), (1774, (-1 : Int)), (1780, (-1 : Int)), (1782, (-1 : Int)), (1784, (-1 : Int)), (1796, (-1 : Int)), (1797, (-1 : Int)), (1798, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1812, (-1 : Int)), (1814, (-1 : Int)), (1816, (-1 : Int)), (1828, (-1 : Int)), (1829, (-1 : Int)), (1830, (-1 : Int)), (1832, (-1 : Int)), (1833, (-1 : Int)), (1836, (-1 : Int)), (1837, (-1 : Int)), (1838, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1860, (-1 : Int)), (1861, (-1 : Int)), (1862, (-1 : Int)), (1864, (-1 : Int)), (1868, (-1 : Int)), (1876, (-1 : Int)), (1892, (-1 : Int)), (1893, (-1 : Int)), (1894, (-1 : Int)), (1896, (-1 : Int)), (1897, (-1 : Int)), (1900, (-1 : Int)), (1901, (-1 : Int)), (1902, (-1 : Int)), (1908, (-1 : Int)), (1910, (-1 : Int)), (1912, (-1 : Int)), (1924, (-1 : Int)), (1925, (-1 : Int)), (1926, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (1940, (-1 : Int)), (1942, (-1 : Int)), (1944, (-1 : Int)), (1956, (-1 : Int)), (1957, (-1 : Int)), (1958, (-1 : Int)), (1960, (-1 : Int)), (1961, (-1 : Int)), (1964, (-1 : Int)), (1965, (-1 : Int)), (1966, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (1988, (-1 : Int)), (1989, (-1 : Int)), (1990, (-1 : Int)), (1992, (-1 : Int)), (1996, (-1 : Int)), (2004, (-1 : Int)), (2020, (-1 : Int)), (2021, (-1 : Int)), (2022, (-1 : Int)), (2024, (-1 : Int)), (2025, (-1 : Int)), (2028, (-1 : Int)), (2029, (-1 : Int)), (2030, (-1 : Int)), (2036, (-1 : Int)), (2038, (-1 : Int)), (2040, (-1 : Int)), (2052, (-1 : Int)), (2053, (-1 : Int)), (2054, (-1 : Int)), (2056, (-1 : Int)), (2060, (-1 : Int)), (2068, (-1 : Int)), (2084, (-1 : Int)), (2085, (-1 : Int)), (2086, (-1 : Int)), (2088, (-1 : Int)), (2092, (-1 : Int)), (2100, (-1 : Int)), (2116, (-1 : Int))], none, some (-1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part8_eq : erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part8 = erdos1011LPSelectRows (coverPreRows 10 5 239 2 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 239)) [0, 211, 222, 240, 246, 252, 254, 255, 256] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part8, r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part8_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part9 : List Erdos1011Row := [⟨[(1174, (-1 : Int)), (1206, (-1 : Int)), (1238, (-1 : Int)), (1272, (-1 : Int)), (1300, (-1 : Int)), (1302, (-1 : Int)), (1304, (-1 : Int)), (1332, (-1 : Int)), (1334, (-1 : Int)), (1336, (-1 : Int)), (1364, (-1 : Int)), (1366, (-1 : Int)), (1368, (-1 : Int)), (1389, (-1 : Int)), (1414, (-1 : Int)), (1420, (-1 : Int)), (1421, (-1 : Int)), (1422, (-1 : Int)), (1430, (-1 : Int)), (1446, (-1 : Int)), (1452, (-1 : Int)), (1453, (-1 : Int)), (1454, (-1 : Int)), (1462, (-1 : Int)), (1478, (-1 : Int)), (1484, (-1 : Int)), (1485, (-1 : Int)), (1486, (-1 : Int)), (1494, (-1 : Int)), (1509, (-1 : Int)), (1512, (-1 : Int)), (1513, (-1 : Int)), (1517, (-1 : Int)), (1528, (-1 : Int)), (1540, (-1 : Int)), (1541, (-1 : Int)), (1542, (-1 : Int)), (1544, (-1 : Int)), (1545, (-1 : Int)), (1548, (-1 : Int)), (1549, (-1 : Int)), (1550, (-1 : Int)), (1556, (-1 : Int)), (1558, (-1 : Int)), (1560, (-1 : Int)), (1572, (-1 : Int)), (1573, (-1 : Int)), (1574, (-1 : Int)), (1576, (-1 : Int)), (1577, (-1 : Int)), (1580, (-1 : Int)), (1581, (-1 : Int)), (1582, (-1 : Int)), (1588, (-1 : Int)), (1590, (-1 : Int)), (1592, (-1 : Int)), (1604, (-1 : Int)), (1605, (-1 : Int)), (1606, (-1 : Int)), (1608, (-1 : Int)), (1612, (-1 : Int)), (1620, (-1 : Int)), (1645, (-1 : Int)), (1670, (-1 : Int)), (1676, (-1 : Int)), (1677, (-1 : Int)), (1678, (-1 : Int)), (1686, (-1 : Int)), (1702, (-1 : Int)), (1708, (-1 : Int)), (1709, (-1 : Int)), (1710, (-1 : Int)), (1718, (-1 : Int)), (1734, (-1 : Int)), (1740, (-1 : Int)), (1741, (-1 : Int)), (1742, (-1 : Int)), (1750, (-1 : Int)), (1765, (-1 : Int)), (1768, (-1 : Int)), (1769, (-1 : Int)), (1773, (-1 : Int)), (1784, (-1 : Int)), (1796, (-1 : Int)), (1797, (-1 : Int)), (1798, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1812, (-1 : Int)), (1814, (-1 : Int)), (1816, (-1 : Int)), (1828, (-1 : Int)), (1829, (-1 : Int)), (1830, (-1 : Int)), (1832, (-1 : Int)), (1833, (-1 : Int)), (1836, (-1 : Int)), (1837, (-1 : Int)), (1838, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1860, (-1 : Int)), (1861, (-1 : Int)), (1862, (-1 : Int)), (1864, (-1 : Int)), (1868, (-1 : Int)), (1876, (-1 : Int)), (1901, (-1 : Int)), (1926, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (1942, (-1 : Int)), (1958, (-1 : Int)), (1964, (-1 : Int)), (1965, (-1 : Int)), (1966, (-1 : Int)), (1974, (-1 : Int)), (1990, (-1 : Int)), (1996, (-1 : Int)), (2021, (-1 : Int)), (2024, (-1 : Int)), (2025, (-1 : Int)), (2029, (-1 : Int)), (2040, (-1 : Int)), (2052, (-1 : Int)), (2053, (-1 : Int)), (2054, (-1 : Int)), (2056, (-1 : Int)), (2060, (-1 : Int)), (2068, (-1 : Int)), (2084, (-1 : Int)), (2085, (-1 : Int)), (2086, (-1 : Int)), (2088, (-1 : Int)), (2092, (-1 : Int)), (2100, (-1 : Int)), (2116, (-1 : Int)), (2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (13, (-1 : Int)), (17, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (37, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (56, (-1 : Int)), (89, (-1 : Int))], none, some (-1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part9, r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part9,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 1, 2, 0, 0, 1, 2, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a5l5_R239J101t2_sparse8 : List Erdos1011Row := (erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part0 ++ (erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part1 ++ (erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part2 ++ (erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part3 ++ (erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part4 ++ (erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part5 ++ (erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part6 ++ (erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part7 ++ (erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part8 ++ erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part9)))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R239J101t2_sparse8, r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part0 ++ (erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part1 ++ (erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part2 ++ (erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part3 ++ (erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part4 ++ (erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part5 ++ (erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part6 ++ (erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part7 ++ (erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part8 ++ erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part9))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part8_sub r h
  exact erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_part9_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R239J101t2_sparse8_subset
end ProofLab.Erdos1011N41
