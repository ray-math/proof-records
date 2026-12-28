import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int)), (14, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(8, (1 : Int)), (18, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (6, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (38, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(25, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int)), (110, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (140, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (141, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (172, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (430, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part0_eq : erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part0 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 3) [0, 2, 6, 8, 26, 40, 64, 68, 75, 100, 110, 111, 137, 161, 163, 164, 176, 409, 411, 498, 505, 640, 654, 655] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part0, r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part1 : List Erdos1011Row := [⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(654, (1 : Int)), (13, (-1 : Int)), (15, (-1 : Int)), (19, (-1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(110, (1 : Int)), (140, (1 : Int)), (172, (1 : Int)), (505, (2 : Int)), (614, (1 : Int)), (622, (3 : Int)), (644, (1 : Int)), (652, (3 : Int)), (654, (2 : Int)), (676, (1 : Int)), (684, (3 : Int)), (686, (2 : Int)), (761, (2 : Int)), (889, (2 : Int)), (1001, (2 : Int)), (1005, (2 : Int)), (1013, (2 : Int)), (1016, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-16 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part1_eq : erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part1 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 3) [656, 679, 700, 701, 702, 710, 712, 718, 728, 729, 730, 733, 824, 827, 1029, 1032, 1200, 1201, 1214, 1245, 1247, 1267, 1270, 1444] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part1, r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part2 : List Erdos1011Row := [⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part2_eq : erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part2 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 3) [1606, 1607, 1610, 1611, 1612, 1613, 1614] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part2, r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part3 : List Erdos1011Row := [⟨[(1165, (1 : Int)), (141, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1454, (1 : Int)), (430, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part3_eq : erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part3 = erdos1011LPSelectRows (coverPreRows 10 7 503 3 (erdos1011CapUniverse 10 7 5) (erdos1011CandPairs 10 7) (erdos1011CoverCandidates 10 7 5 503)) [5, 24] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part3, r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part3_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a5l7_R503J405t3_sparse3 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part0 ++ (erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part1 ++ (erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part2 ++ erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part3)))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R503J405t3_sparse3, r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part0 ++ (erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part1 ++ (erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part2 ++ erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part3))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part2_sub r h
  exact erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_part3_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R503J405t3_sparse3_subset
end ProofLab.Erdos1011N41
