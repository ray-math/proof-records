import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (16, (1 : Int)), (46, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(14, (1 : Int)), (17, (1 : Int)), (47, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (205, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part0_eq : erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part0 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 3) [0, 36, 50, 51, 64, 86, 87, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 160, 171, 191, 202, 234, 253, 279] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part0, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part1 : List Erdos1011Row := [⟨[(17, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (278, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (301, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (310, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (333, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (342, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (358, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (364, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (365, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (372, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (397, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (406, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (429, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (438, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (493, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (525, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part1_eq : erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part1 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 3) [290, 322, 341, 379, 398, 454, 484, 508, 516, 518, 523, 526, 528, 561, 580, 618, 637, 693, 723, 769, 788, 844, 874, 938] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part1, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part2 : List Erdos1011Row := [⟨[(16, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (598, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (617, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (621, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(630, (1 : Int)), (14, (-1 : Int)), (19, (-1 : Int)), (49, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(646, (1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (662, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (664, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (717, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (749, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (781, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part2_eq : erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part2 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 3) [968, 1056, 1100, 1134, 1136, 1139, 1142, 1144, 1149, 1152, 1153, 1167, 1183, 1187, 1206, 1215, 1216, 1244, 1263, 1319, 1349, 1395, 1414, 1470] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part2, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part3 : List Erdos1011Row := [⟨[(15, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (813, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (822, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (845, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (909, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (918, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (941, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (950, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part3_eq : erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part3 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 3) [1500, 1564, 1595, 1682, 1726, 1759, 1763, 1764, 1778, 1779, 1780, 1782, 1791, 1796, 1797, 1800, 1802, 1804, 1857, 1887, 1951, 1981, 2069, 2113] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part3, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part4 : List Erdos1011Row := [⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1046, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1097, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1101, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1110, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(358, (2 : Int)), (364, (2 : Int)), (366, (2 : Int)), (372, (2 : Int)), (374, (2 : Int)), (614, (2 : Int)), (620, (2 : Int)), (622, (2 : Int)), (628, (2 : Int)), (630, (2 : Int)), (870, (4 : Int)), (876, (4 : Int)), (878, (4 : Int)), (884, (4 : Int)), (886, (4 : Int)), (1097, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-6 : Int)⟩,
    ⟨[(358, (1 : Int)), (364, (1 : Int)), (372, (1 : Int)), (614, (1 : Int)), (620, (1 : Int)), (628, (1 : Int)), (870, (3 : Int)), (876, (3 : Int)), (878, (2 : Int)), (884, (3 : Int)), (886, (2 : Int)), (1097, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-12 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part4_eq : erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part4 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 3) [2187, 2217, 2305, 2349, 2447, 2492, 2590, 2619, 2680, 2776, 2797, 2954, 2955, 2956, 2957, 2958, 2959, 2963] := by
  decide +kernel
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part4, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part5 : List Erdos1011Row := [⟨[(2, (-1 : Int)), (13, (-1 : Int)), (45, (-1 : Int)), (46, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (141, (1 : Int)), (173, (1 : Int)), (205, (1 : Int)), (237, (1 : Int)), (269, (1 : Int)), (301, (1 : Int)), (333, (1 : Int)), (365, (1 : Int)), (397, (1 : Int)), (429, (1 : Int)), (461, (1 : Int)), (493, (1 : Int)), (525, (1 : Int)), (557, (1 : Int)), (589, (1 : Int)), (621, (1 : Int)), (653, (1 : Int)), (685, (1 : Int)), (717, (1 : Int)), (749, (1 : Int)), (781, (1 : Int)), (813, (1 : Int)), (845, (1 : Int)), (877, (1 : Int)), (909, (1 : Int)), (941, (1 : Int)), (973, (1 : Int)), (1005, (1 : Int)), (1037, (1 : Int)), (1069, (1 : Int)), (1101, (1 : Int))], none, some (30 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part5_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part5, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part5,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 0, 1, 2, 2, 2, 2, 2, 2])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part6 : List Erdos1011Row := [⟨[(5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (13, (-1 : Int)), (24, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int)), (150, (1 : Int)), (182, (1 : Int)), (214, (1 : Int)), (246, (1 : Int)), (278, (1 : Int)), (310, (1 : Int)), (342, (1 : Int)), (374, (1 : Int)), (406, (1 : Int)), (438, (1 : Int)), (470, (1 : Int)), (502, (1 : Int)), (534, (1 : Int)), (566, (1 : Int)), (598, (1 : Int)), (630, (1 : Int)), (662, (1 : Int)), (694, (1 : Int)), (726, (1 : Int)), (758, (1 : Int)), (790, (1 : Int)), (822, (1 : Int)), (854, (1 : Int)), (886, (1 : Int)), (918, (1 : Int)), (950, (1 : Int)), (982, (1 : Int)), (1014, (1 : Int)), (1046, (1 : Int)), (1078, (1 : Int)), (1110, (1 : Int))], none, some (30 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part6_sub : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part6, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  simp only [erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part6,List.mem_cons,List.not_mem_nil,or_false] at hr
  subst r
  apply rainbow_into_rows
  apply rainbow_colour_mem (col := [0, 1, 2, 1, 2, 0, 0, 0, 0, 0])
  · exact (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (colouring_append (by decide : ([] : List Nat) ∈ erdos1011ColouringLists 0) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 1 ∈ ([0,1,2] : List Nat))) (by decide : 2 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat))) (by decide : 0 ∈ ([0,1,2] : List Nat)))
  · decide +kernel
def erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10 : List Erdos1011Row := (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part0 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part1 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part2 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part3 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part4 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part5 ++ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part6))))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_subset : ∀ r ∈ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10, r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part0 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part1 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part2 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part3 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part4 ++ (erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part5 ++ erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part6)))))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part3_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part4_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part5_sub r h
  exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_part6_sub r hr
#print axioms erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_subset
end ProofLab.Erdos1011N41
