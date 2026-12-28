import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int)), (17, (1 : Int)), (37, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (36, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(25, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (12 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (358, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (364, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (388, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (420, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part0_eq : erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part0 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 255 149 2) [0, 1, 3, 36, 38, 39, 46, 64, 66, 75, 85, 86, 100, 110, 120, 121, 122, 123, 311, 319, 350, 389, 495, 500] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part0, r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part1 : List Erdos1011Row := [⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(910, (1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (35, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (58, (-1 : Int)), (59, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part1_eq : erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part1 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 255 149 2) [633, 634, 636, 644, 652, 654, 660, 661, 675, 714, 820, 823, 964, 979, 991, 993, 1024, 1025, 1029, 1033, 1044, 1070, 1072, 1086] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part1, r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part2 : List Erdos1011Row := [⟨[(68, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (934, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (940, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (942, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(358, (1 : Int)), (364, (1 : Int)), (388, (1 : Int)), (420, (1 : Int)), (505, (1 : Int)), (614, (1 : Int)), (620, (1 : Int)), (644, (1 : Int)), (676, (1 : Int)), (761, (1 : Int)), (870, (3 : Int)), (876, (3 : Int)), (878, (2 : Int)), (889, (1 : Int)), (900, (3 : Int)), (902, (2 : Int)), (908, (2 : Int)), (910, (1 : Int)), (932, (3 : Int)), (934, (2 : Int)), (940, (2 : Int)), (942, (1 : Int)), (1001, (1 : Int)), (1013, (1 : Int)), (1016, (1 : Int)), (1017, (3 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-7 : Int)⟩,
    ⟨[(358, (1 : Int)), (364, (1 : Int)), (388, (1 : Int)), (420, (1 : Int)), (614, (1 : Int)), (620, (1 : Int)), (644, (1 : Int)), (676, (1 : Int)), (870, (3 : Int)), (876, (3 : Int)), (878, (2 : Int)), (900, (3 : Int)), (902, (2 : Int)), (908, (2 : Int)), (910, (1 : Int)), (932, (3 : Int)), (934, (2 : Int)), (940, (2 : Int)), (942, (1 : Int)), (1017, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-10 : Int)⟩,
    ⟨[(505, (2 : Int)), (761, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (889, (2 : Int)), (900, (2 : Int)), (932, (2 : Int)), (1001, (2 : Int)), (1013, (2 : Int)), (1016, (2 : Int)), (1017, (4 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-12 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part2_eq : erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part2 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 255 149 2) [1098, 1099, 1102, 1105, 1116, 1127, 1190, 1191, 1237, 1238, 1259, 1260, 1262, 1272, 1275, 1276, 1553, 1554, 1573, 1713, 1714, 1716, 1717, 1718] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part2, r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7 : List Erdos1011Row := (erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part0 ++ (erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part1 ++ erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part2))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_subset : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7, r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part0 ++ (erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part1 ++ erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part2)) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part1_sub r h
  exact erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_part2_sub r hr
#print axioms erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse7_subset
end ProofLab.Erdos1011N41
