import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part0 : List Erdos1011Row := [⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(8, (1 : Int)), (18, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (7, (1 : Int)), (37, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(3, (1 : Int)), (8, (1 : Int)), (38, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(5, (1 : Int)), (6, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(18, (1 : Int)), (28, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(16, (1 : Int)), (17, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(17, (1 : Int)), (18, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (37, (1 : Int)), (67, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(36, (1 : Int)), (38, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(37, (1 : Int)), (38, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (12 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part0_eq : erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part0 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 3) [3, 6, 8, 18, 19, 26, 36, 40, 41, 49, 58, 61, 64, 75, 85, 94, 95, 97, 100, 110, 111, 120, 121, 122] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part0, r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part1 : List Erdos1011Row := [⟨[(89, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (110, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (140, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(142, (1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (35, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (172, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(620, (1 : Int)), (39, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(646, (1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(654, (1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(684, (1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part1_eq : erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part1 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 3) [123, 133, 157, 162, 164, 172, 634, 636, 638, 643, 644, 651, 652, 675, 680, 681, 697, 698, 706, 711, 714, 716, 718, 723] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part1, r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part2 : List Erdos1011Row := [⟨[(39, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(932, (1 : Int)), (68, (-1 : Int)), (69, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(110, (1 : Int)), (140, (1 : Int)), (172, (1 : Int)), (614, (1 : Int)), (622, (3 : Int)), (644, (1 : Int)), (652, (3 : Int)), (654, (2 : Int)), (676, (1 : Int)), (684, (3 : Int)), (686, (2 : Int)), (1017, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-18 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part2_eq : erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part2 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 3) [725, 731, 732, 828, 1097, 1268, 1269, 1270, 1272, 1273, 1274, 1275, 1276, 1277, 1278, 1279, 1281, 1282, 1554, 1713, 1714, 1715, 1719, 1720] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part2, r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part3 : List Erdos1011Row := [⟨[(6, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part3_eq : erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part3 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 503 405 3) [1722] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part3, r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13 : List Erdos1011Row := (erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part0 ++ (erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part1 ++ (erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part2 ++ erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part3)))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_subset : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13, r ∈ erdos1011LPRows 10 7 6 71 19 1 503 405 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part0 ++ (erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part1 ++ (erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part2 ++ erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part3))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part2_sub r h
  exact erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_part3_sub r hr
#print axioms erdos1011LP_n41_s10a6l7edge_R503J405t3_sparse13_subset
end ProofLab.Erdos1011N41
