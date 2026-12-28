import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(57, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (248, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (276, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (280, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (308, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (312, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (340, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part0_eq : erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part0 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 101 2) [0, 5, 8, 36, 64, 85, 86, 129, 180, 181, 211, 212, 264, 304, 348, 355, 362, 405, 408, 412, 416, 418, 490, 501] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part0, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part1 : List Erdos1011Row := [⟨[(57, (1 : Int)), (344, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (504, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (532, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (564, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part1_eq : erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part1 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 101 2) [512, 538, 540, 589, 590, 593, 647, 650, 732, 733, 734, 793, 797, 800, 805, 879, 890, 901, 973, 977, 984, 990, 993, 995] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part1, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part2 : List Erdos1011Row := [⟨[(57, (1 : Int)), (596, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (600, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(628, (1 : Int)), (49, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part2_eq : erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part2 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 101 2) [1103, 1119, 1135, 1161, 1162, 1164, 1166, 1178, 1180, 1216, 1219, 1229, 1272, 1276, 1359, 1364, 1386, 1387, 1388, 1401, 1402, 1403, 1419, 1420] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part2, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part3 : List Erdos1011Row := [⟨[(47, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (760, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(772, (1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (792, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (820, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part3_eq : erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part3 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 101 2) [1426, 1427, 1431, 1434, 1436, 1504, 1505, 1515, 1516, 1526, 1527, 1597, 1598, 1609, 1610, 1616, 1620, 1727, 1729, 1743, 1745, 1759, 1761, 1773] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part3, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part4 : List Erdos1011Row := [⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part4_eq : erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part4 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 101 2) [1788, 1806, 1807, 1810, 1814, 1851, 1852, 1854, 1855, 1856, 1857, 1858, 1897, 1902, 1991, 1996, 2064, 2123, 2130, 2154, 2219, 2221, 2226, 2230] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part4, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part5 : List Erdos1011Row := [⟨[(49, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1044, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1048, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1080, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1108, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(870, (2 : Int)), (876, (2 : Int)), (884, (2 : Int)), (969, (2 : Int)), (996, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-22 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part5_eq : erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part5 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 101 2) [2232, 2238, 2243, 2350, 2351, 2366, 2367, 2382, 2383, 2492, 2493, 2501, 2508, 2518, 2524, 2525, 2611, 2613, 2716, 2854, 2855, 2856, 2857, 2858] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part5, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part5_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part6 : List Erdos1011Row := [⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part6_eq : erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part6 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 101 2) [2859] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part6, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part6_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part7 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (13, (-1 : Int)), (17, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (28, (-1 : Int)), (29, (-1 : Int)), (37, (-1 : Int)), (56, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int)), (150, (1 : Int)), (182, (1 : Int)), (214, (1 : Int)), (248, (1 : Int)), (276, (1 : Int)), (278, (1 : Int)), (280, (1 : Int)), (308, (1 : Int)), (310, (1 : Int)), (312, (1 : Int)), (340, (1 : Int)), (342, (1 : Int)), (344, (1 : Int)), (374, (1 : Int)), (406, (1 : Int)), (438, (1 : Int)), (470, (1 : Int)), (500, (1 : Int)), (502, (1 : Int)), (504, (1 : Int)), (532, (1 : Int)), (534, (1 : Int)), (536, (1 : Int)), (564, (1 : Int)), (566, (1 : Int)), (568, (1 : Int)), (596, (1 : Int)), (598, (1 : Int)), (600, (1 : Int)), (630, (1 : Int)), (662, (1 : Int)), (694, (1 : Int)), (726, (1 : Int)), (756, (1 : Int)), (758, (1 : Int)), (760, (1 : Int)), (788, (1 : Int)), (790, (1 : Int)), (792, (1 : Int)), (820, (1 : Int)), (822, (1 : Int)), (824, (1 : Int)), (852, (1 : Int)), (854, (1 : Int)), (856, (1 : Int)), (886, (1 : Int)), (918, (1 : Int)), (950, (1 : Int)), (982, (1 : Int)), (1012, (1 : Int)), (1014, (1 : Int)), (1016, (1 : Int)), (1044, (1 : Int)), (1046, (1 : Int)), (1048, (1 : Int)), (1076, (1 : Int)), (1078, (1 : Int)), (1080, (1 : Int)), (1108, (1 : Int))], none, some (58 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part7, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part7,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 2, 0, 0, 1, 0, 0])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part0 ++ (erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part1 ++ (erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part2 ++ (erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part3 ++ (erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part4 ++ (erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part5 ++ (erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part6 ++ erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part7)))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part0 ++ (erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part1 ++ (erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part2 ++ (erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part3 ++ (erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part4 ++ (erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part5 ++ (erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part6 ++ erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part7))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part6_sub r h
  exact erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_part7_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R255J101t2_sparse7_subset
end ProofLab.Erdos1011N41
