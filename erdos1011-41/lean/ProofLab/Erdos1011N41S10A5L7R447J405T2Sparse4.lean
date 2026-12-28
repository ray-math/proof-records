import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (59, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(25, (1 : Int)), (137, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (166, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (172, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (261, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (265, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (294, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part0_eq : erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part0 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 447 405 2) [0, 3, 36, 38, 49, 64, 85, 100, 103, 159, 163, 172, 176, 184, 205, 238, 241, 251, 253, 256, 259, 264, 268, 276] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part0, r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part1 : List Erdos1011Row := [⟨[(37, (1 : Int)), (300, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (302, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (389, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (393, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (398, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (422, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (428, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(516, (1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (517, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (518, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (524, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part1_eq : erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part1 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 447 405 2) [284, 289, 300, 327, 356, 361, 373, 376, 383, 388, 396, 404, 409, 420, 460, 497, 506, 515, 520, 528, 529, 536, 540, 547] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part1, r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part2 : List Erdos1011Row := [⟨[(37, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (526, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (548, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part2_eq : erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part2 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 447 405 2) [555, 564, 572, 577, 583, 587, 592, 599, 617, 627, 638, 640, 642, 648, 679, 694, 721, 722, 728, 729, 730, 733, 737, 743] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part2, r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part3 : List Erdos1011Row := [⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (773, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (806, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (812, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (814, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (824, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part3_eq : erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part3 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 447 405 2) [782, 830, 836, 864, 875, 880, 902, 916, 924, 942, 960, 987, 1035, 1044, 1063, 1087, 1107, 1121, 1129, 1147, 1162, 1201, 1210, 1245] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part3, r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part4 : List Erdos1011Row := [⟨[(89, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1076, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(166, (1 : Int)), (172, (1 : Int)), (505, (1 : Int)), (568, (1 : Int)), (614, (1 : Int)), (620, (1 : Int)), (644, (1 : Int)), (678, (3 : Int)), (684, (3 : Int)), (686, (2 : Int)), (761, (1 : Int)), (824, (1 : Int)), (889, (1 : Int)), (952, (1 : Int)), (1001, (1 : Int)), (1013, (1 : Int)), (1016, (1 : Int)), (1064, (1 : Int)), (1076, (1 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-18 : Int)⟩,
    ⟨[(166, (1 : Int)), (172, (1 : Int)), (614, (1 : Int)), (620, (1 : Int)), (644, (1 : Int)), (678, (3 : Int)), (684, (3 : Int)), (686, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-24 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part4_eq : erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part4 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 447 405 2) [1248, 1269, 1270, 1283, 1331, 1332, 1349, 1353, 1354, 1372, 1445, 1446, 1605, 1606, 1607, 1609, 1610, 1611, 1612, 1613, 1614] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part4, r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part5 : List Erdos1011Row := [⟨[(1188, (1 : Int)), (1190, (1 : Int)), (1192, (1 : Int)), (1196, (1 : Int)), (1198, (1 : Int)), (1204, (1 : Int)), (1206, (1 : Int)), (1208, (1 : Int)), (1316, (1 : Int)), (1318, (1 : Int)), (1320, (1 : Int)), (1324, (1 : Int)), (1326, (1 : Int)), (1332, (1 : Int)), (1334, (1 : Int)), (1336, (1 : Int)), (1444, (1 : Int)), (1446, (1 : Int)), (1448, (1 : Int)), (1452, (1 : Int)), (1454, (1 : Int)), (1460, (1 : Int)), (1462, (1 : Int)), (1464, (1 : Int)), (1572, (1 : Int)), (1574, (1 : Int)), (1576, (1 : Int)), (1580, (1 : Int)), (1582, (1 : Int)), (1588, (1 : Int)), (1590, (1 : Int)), (1592, (1 : Int)), (1636, (1 : Int)), (1637, (1 : Int)), (1638, (1 : Int)), (1640, (1 : Int)), (1641, (1 : Int)), (1644, (1 : Int)), (1645, (1 : Int)), (1646, (1 : Int)), (1652, (1 : Int)), (1653, (1 : Int)), (1654, (1 : Int)), (1656, (1 : Int)), (1657, (1 : Int)), (1668, (1 : Int)), (1669, (1 : Int)), (1670, (1 : Int)), (1672, (1 : Int)), (1673, (1 : Int)), (1676, (1 : Int)), (1677, (1 : Int)), (1678, (1 : Int)), (1700, (1 : Int)), (1702, (1 : Int)), (1704, (1 : Int)), (1708, (1 : Int)), (1710, (1 : Int)), (1716, (1 : Int)), (1718, (1 : Int)), (1720, (1 : Int)), (1764, (1 : Int)), (1765, (1 : Int)), (1766, (1 : Int)), (1768, (1 : Int)), (1769, (1 : Int)), (1772, (1 : Int)), (1773, (1 : Int)), (1774, (1 : Int)), (1780, (1 : Int)), (1781, (1 : Int)), (1782, (1 : Int)), (1784, (1 : Int)), (1785, (1 : Int)), (1796, (1 : Int)), (1797, (1 : Int)), (1798, (1 : Int)), (1800, (1 : Int)), (1801, (1 : Int)), (1804, (1 : Int)), (1805, (1 : Int)), (1806, (1 : Int)), (1828, (1 : Int)), (1830, (1 : Int)), (1832, (1 : Int)), (1836, (1 : Int)), (1838, (1 : Int)), (1844, (1 : Int)), (1846, (1 : Int)), (1848, (1 : Int)), (1892, (1 : Int)), (1893, (1 : Int)), (1894, (1 : Int)), (1896, (1 : Int)), (1897, (1 : Int)), (1900, (1 : Int)), (1901, (1 : Int)), (1902, (1 : Int)), (1908, (1 : Int)), (1909, (1 : Int)), (1910, (1 : Int)), (1912, (1 : Int)), (1913, (1 : Int)), (1924, (1 : Int)), (1925, (1 : Int)), (1926, (1 : Int)), (1928, (1 : Int)), (1929, (1 : Int)), (1932, (1 : Int)), (1933, (1 : Int)), (1934, (1 : Int)), (1956, (1 : Int)), (1958, (1 : Int)), (1960, (1 : Int)), (1964, (1 : Int)), (1966, (1 : Int)), (1972, (1 : Int)), (1974, (1 : Int)), (1976, (1 : Int)), (2020, (1 : Int)), (2021, (1 : Int)), (2022, (1 : Int)), (2024, (1 : Int)), (2025, (1 : Int)), (2028, (1 : Int)), (2029, (1 : Int)), (2030, (1 : Int)), (2036, (1 : Int)), (2037, (1 : Int)), (2038, (1 : Int)), (2040, (1 : Int)), (2052, (1 : Int)), (2053, (1 : Int)), (2054, (1 : Int)), (2056, (1 : Int)), (2060, (1 : Int)), (2084, (1 : Int)), (2086, (1 : Int)), (2088, (1 : Int)), (2092, (1 : Int)), (2100, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1206, (1 : Int)), (182, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1318, (1 : Int)), (294, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1324, (1 : Int)), (300, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1326, (1 : Int)), (302, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1334, (1 : Int)), (310, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1446, (1 : Int)), (422, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1452, (1 : Int)), (428, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1454, (1 : Int)), (430, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1462, (1 : Int)), (438, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1574, (1 : Int)), (550, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1580, (1 : Int)), (556, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1582, (1 : Int)), (558, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1590, (1 : Int)), (566, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1673, (1 : Int)), (649, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1718, (1 : Int)), (694, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1773, (1 : Int)), (749, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1797, (1 : Int)), (773, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1801, (1 : Int)), (777, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1805, (1 : Int)), (781, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1830, (1 : Int)), (806, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1836, (1 : Int)), (812, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1838, (1 : Int)), (814, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1846, (1 : Int)), (822, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part5_eq : erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part5 = erdos1011LPSelectRows (coverPreRows 10 7 447 2 (erdos1011CapUniverse 10 7 5) (erdos1011CandPairs 10 7) (erdos1011CoverCandidates 10 7 5 447)) [0, 7, 10, 12, 13, 15, 18, 20, 21, 23, 26, 28, 29, 31, 50, 60, 68, 76, 79, 81, 84, 86, 87, 89] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part5, r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part5_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part6 : List Erdos1011Row := [⟨[(1901, (1 : Int)), (877, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1925, (1 : Int)), (901, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1929, (1 : Int)), (905, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1933, (1 : Int)), (909, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1958, (1 : Int)), (934, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1964, (1 : Int)), (940, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1966, (1 : Int)), (942, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1974, (1 : Int)), (950, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2029, (1 : Int)), (1005, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2053, (1 : Int)), (1029, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2086, (1 : Int)), (1062, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2092, (1 : Int)), (1068, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1188, (-1 : Int)), (1190, (-1 : Int)), (1192, (-1 : Int)), (1196, (-1 : Int)), (1198, (-1 : Int)), (1204, (-1 : Int)), (1206, (-1 : Int)), (1208, (-1 : Int)), (1316, (-1 : Int)), (1318, (-1 : Int)), (1320, (-1 : Int)), (1324, (-1 : Int)), (1326, (-1 : Int)), (1332, (-1 : Int)), (1334, (-1 : Int)), (1336, (-1 : Int)), (1444, (-1 : Int)), (1446, (-1 : Int)), (1448, (-1 : Int)), (1452, (-1 : Int)), (1454, (-1 : Int)), (1460, (-1 : Int)), (1462, (-1 : Int)), (1464, (-1 : Int)), (1572, (-1 : Int)), (1574, (-1 : Int)), (1576, (-1 : Int)), (1580, (-1 : Int)), (1582, (-1 : Int)), (1588, (-1 : Int)), (1590, (-1 : Int)), (1592, (-1 : Int)), (1700, (-1 : Int)), (1702, (-1 : Int)), (1704, (-1 : Int)), (1708, (-1 : Int)), (1710, (-1 : Int)), (1716, (-1 : Int)), (1718, (-1 : Int)), (1720, (-1 : Int)), (1828, (-1 : Int)), (1830, (-1 : Int)), (1832, (-1 : Int)), (1836, (-1 : Int)), (1838, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1956, (-1 : Int)), (1958, (-1 : Int)), (1960, (-1 : Int)), (1964, (-1 : Int)), (1966, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (2084, (-1 : Int)), (2086, (-1 : Int)), (2088, (-1 : Int)), (2092, (-1 : Int)), (2100, (-1 : Int))], none, some (-1 : Int)⟩,
    ⟨[(1636, (-1 : Int)), (1637, (-1 : Int)), (1638, (-1 : Int)), (1640, (-1 : Int)), (1641, (-1 : Int)), (1644, (-1 : Int)), (1645, (-1 : Int)), (1646, (-1 : Int)), (1652, (-1 : Int)), (1653, (-1 : Int)), (1654, (-1 : Int)), (1656, (-1 : Int)), (1657, (-1 : Int)), (1668, (-1 : Int)), (1669, (-1 : Int)), (1670, (-1 : Int)), (1672, (-1 : Int)), (1673, (-1 : Int)), (1676, (-1 : Int)), (1677, (-1 : Int)), (1678, (-1 : Int)), (1700, (-1 : Int)), (1702, (-1 : Int)), (1704, (-1 : Int)), (1708, (-1 : Int)), (1710, (-1 : Int)), (1716, (-1 : Int)), (1718, (-1 : Int)), (1720, (-1 : Int)), (1764, (-1 : Int)), (1765, (-1 : Int)), (1766, (-1 : Int)), (1768, (-1 : Int)), (1769, (-1 : Int)), (1772, (-1 : Int)), (1773, (-1 : Int)), (1774, (-1 : Int)), (1780, (-1 : Int)), (1781, (-1 : Int)), (1782, (-1 : Int)), (1784, (-1 : Int)), (1785, (-1 : Int)), (1796, (-1 : Int)), (1797, (-1 : Int)), (1798, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1828, (-1 : Int)), (1830, (-1 : Int)), (1832, (-1 : Int)), (1836, (-1 : Int)), (1838, (-1 : Int)), (1844, (-1 : Int)), (1846, (-1 : Int)), (1848, (-1 : Int)), (1892, (-1 : Int)), (1893, (-1 : Int)), (1894, (-1 : Int)), (1896, (-1 : Int)), (1897, (-1 : Int)), (1900, (-1 : Int)), (1901, (-1 : Int)), (1902, (-1 : Int)), (1908, (-1 : Int)), (1909, (-1 : Int)), (1910, (-1 : Int)), (1912, (-1 : Int)), (1913, (-1 : Int)), (1924, (-1 : Int)), (1925, (-1 : Int)), (1926, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (1956, (-1 : Int)), (1958, (-1 : Int)), (1960, (-1 : Int)), (1964, (-1 : Int)), (1966, (-1 : Int)), (1972, (-1 : Int)), (1974, (-1 : Int)), (1976, (-1 : Int)), (2020, (-1 : Int)), (2021, (-1 : Int)), (2022, (-1 : Int)), (2024, (-1 : Int)), (2025, (-1 : Int)), (2028, (-1 : Int)), (2029, (-1 : Int)), (2030, (-1 : Int)), (2036, (-1 : Int)), (2037, (-1 : Int)), (2038, (-1 : Int)), (2040, (-1 : Int)), (2052, (-1 : Int)), (2053, (-1 : Int)), (2054, (-1 : Int)), (2056, (-1 : Int)), (2060, (-1 : Int)), (2084, (-1 : Int)), (2086, (-1 : Int)), (2088, (-1 : Int)), (2092, (-1 : Int)), (2100, (-1 : Int))], none, some (-1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part6_eq : erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part6 = erdos1011LPSelectRows (coverPreRows 10 7 447 2 (erdos1011CapUniverse 10 7 5) (erdos1011CandPairs 10 7) (erdos1011CoverCandidates 10 7 5 447)) [97, 105, 108, 110, 113, 115, 116, 118, 126, 133, 138, 140, 142, 143] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part6, r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part6_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part7 : List Erdos1011Row := [⟨[(1206, (-1 : Int)), (1318, (-1 : Int)), (1324, (-1 : Int)), (1326, (-1 : Int)), (1334, (-1 : Int)), (1446, (-1 : Int)), (1452, (-1 : Int)), (1454, (-1 : Int)), (1462, (-1 : Int)), (1574, (-1 : Int)), (1580, (-1 : Int)), (1582, (-1 : Int)), (1590, (-1 : Int)), (1645, (-1 : Int)), (1654, (-1 : Int)), (1669, (-1 : Int)), (1672, (-1 : Int)), (1673, (-1 : Int)), (1677, (-1 : Int)), (1718, (-1 : Int)), (1766, (-1 : Int)), (1772, (-1 : Int)), (1773, (-1 : Int)), (1774, (-1 : Int)), (1782, (-1 : Int)), (1796, (-1 : Int)), (1797, (-1 : Int)), (1798, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1830, (-1 : Int)), (1836, (-1 : Int)), (1838, (-1 : Int)), (1846, (-1 : Int)), (1894, (-1 : Int)), (1900, (-1 : Int)), (1901, (-1 : Int)), (1902, (-1 : Int)), (1910, (-1 : Int)), (1924, (-1 : Int)), (1925, (-1 : Int)), (1926, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (1958, (-1 : Int)), (1964, (-1 : Int)), (1966, (-1 : Int)), (1974, (-1 : Int)), (2022, (-1 : Int)), (2028, (-1 : Int)), (2029, (-1 : Int)), (2030, (-1 : Int)), (2038, (-1 : Int)), (2052, (-1 : Int)), (2053, (-1 : Int)), (2054, (-1 : Int)), (2056, (-1 : Int)), (2060, (-1 : Int)), (2086, (-1 : Int)), (2092, (-1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (35, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int))], none, some (-1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part7_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part7, r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part7,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 1, 0, 1, 2, 0, 0, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part8 : List Erdos1011Row := [⟨[(1669, (-1 : Int)), (1672, (-1 : Int)), (1673, (-1 : Int)), (1677, (-1 : Int)), (1796, (-1 : Int)), (1797, (-1 : Int)), (1798, (-1 : Int)), (1800, (-1 : Int)), (1801, (-1 : Int)), (1804, (-1 : Int)), (1805, (-1 : Int)), (1806, (-1 : Int)), (1924, (-1 : Int)), (1925, (-1 : Int)), (1926, (-1 : Int)), (1928, (-1 : Int)), (1929, (-1 : Int)), (1932, (-1 : Int)), (1933, (-1 : Int)), (1934, (-1 : Int)), (2052, (-1 : Int)), (2053, (-1 : Int)), (2054, (-1 : Int)), (2056, (-1 : Int)), (2060, (-1 : Int)), (2, (-1 : Int)), (4, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (13, (-1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (141, (1 : Int)), (262, (1 : Int)), (268, (1 : Int)), (269, (1 : Int)), (270, (1 : Int)), (390, (1 : Int)), (396, (1 : Int)), (397, (1 : Int)), (398, (1 : Int)), (518, (1 : Int)), (524, (1 : Int)), (525, (1 : Int)), (526, (1 : Int))], none, some (12 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part8_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part8, r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part8,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 0, 1, 0, 2, 1, 0, 0, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part9 : List Erdos1011Row := [⟨[(1641, (-1 : Int)), (1653, (-1 : Int)), (1657, (-1 : Int)), (1673, (-1 : Int)), (1765, (-1 : Int)), (1769, (-1 : Int)), (1773, (-1 : Int)), (1781, (-1 : Int)), (1785, (-1 : Int)), (1797, (-1 : Int)), (1801, (-1 : Int)), (1805, (-1 : Int)), (1893, (-1 : Int)), (1897, (-1 : Int)), (1901, (-1 : Int)), (1909, (-1 : Int)), (1913, (-1 : Int)), (1925, (-1 : Int)), (1929, (-1 : Int)), (1933, (-1 : Int)), (2021, (-1 : Int)), (2025, (-1 : Int)), (2029, (-1 : Int)), (2037, (-1 : Int)), (2053, (-1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (24, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int)), (137, (1 : Int)), (237, (1 : Int)), (261, (1 : Int)), (265, (1 : Int)), (269, (1 : Int)), (365, (1 : Int)), (389, (1 : Int)), (393, (1 : Int)), (397, (1 : Int)), (493, (1 : Int)), (517, (1 : Int)), (521, (1 : Int)), (525, (1 : Int))], none, some (12 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part9_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part9, r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part9,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply cover_into_rows (k := 0)
  apply cover_colour_mem (col := [0, 1, 2, 1, 2, 1, 2, 2, 2, 1])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a5l7_R447J405t2_sparse4 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part0 ++ (erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part1 ++ (erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part2 ++ (erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part3 ++ (erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part4 ++ (erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part5 ++ (erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part6 ++ (erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part7 ++ (erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part8 ++ erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part9)))))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R447J405t2_sparse4, r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part0 ++ (erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part1 ++ (erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part2 ++ (erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part3 ++ (erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part4 ++ (erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part5 ++ (erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part6 ++ (erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part7 ++ (erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part8 ++ erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part9))))))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part5_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part6_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part7_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part8_sub r h
  exact erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_part9_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R447J405t2_sparse4_subset
end ProofLab.Erdos1011N41
