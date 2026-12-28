import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (18, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (7, (1 : Int)), (37, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(3, (1 : Int)), (8, (1 : Int)), (38, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(5, (1 : Int)), (6, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (24, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int)), (17, (1 : Int)), (37, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int)), (18, (1 : Int)), (38, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(17, (1 : Int)), (18, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(28, (1 : Int)), (38, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (12 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(614, (1 : Int)), (19, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part0_eq : erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part0 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 511 405 2) [0, 6, 15, 18, 19, 26, 37, 39, 40, 46, 47, 49, 61, 68, 87, 100, 110, 111, 120, 121, 122, 123, 634, 635] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part0, r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part1 : List Erdos1011Row := [⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(652, (1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(678, (1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (678, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(684, (1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part1_eq : erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part1 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 511 405 2) [636, 638, 644, 651, 675, 681, 682, 685, 695, 696, 697, 707, 709, 714, 715, 717, 723, 724, 725, 726, 729, 730, 1268, 1269] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part1, r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part2 : List Erdos1011Row := [⟨[(7, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(614, (2 : Int)), (620, (2 : Int)), (622, (2 : Int)), (644, (2 : Int)), (646, (2 : Int)), (652, (2 : Int)), (654, (2 : Int)), (676, (2 : Int)), (678, (2 : Int)), (684, (2 : Int)), (686, (2 : Int)), (1017, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-18 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part2_eq : erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part2 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 511 405 2) [1270, 1271, 1272, 1273, 1274, 1275, 1276, 1277, 1278, 1279, 1280, 1281, 1282, 1533, 1714, 1720] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part2, r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9 : List Erdos1011Row := (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part0 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part1 ++ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part2))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_subset : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9, r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part0 ++ (erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part1 ++ erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part2)) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part1_sub r h
  exact erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_part2_sub r hr
#print axioms erdos1011LP_n41_s10a6l7edge_R511J405t2_sparse9_subset
end ProofLab.Erdos1011N41
