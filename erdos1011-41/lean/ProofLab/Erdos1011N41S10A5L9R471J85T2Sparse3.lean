import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (18, (1 : Int)), (48, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(16, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(17, (1 : Int)), (18, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (36, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (48, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (12 : Int)⟩,
    ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(390, (1 : Int)), (15, (-1 : Int)), (18, (-1 : Int)), (58, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part0_eq : erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part0 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 471 85 2) [0, 3, 5, 36, 38, 40, 52, 58, 61, 64, 85, 90, 100, 107, 110, 116, 120, 161, 162, 203, 269, 270, 309, 318] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part0, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part1 : List Erdos1011Row := [⟨[(58, (1 : Int)), (396, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (424, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(436, (1 : Int)), (46, (-1 : Int)), (48, (-1 : Int)), (68, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(652, (1 : Int)), (35, (-1 : Int)), (39, (-1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (653, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (685, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (693, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (697, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part1_eq : erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part1 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 471 85 2) [320, 336, 349, 386, 387, 405, 417, 418, 427, 430, 432, 433, 435, 443, 444, 447, 465, 467, 474, 477, 496, 510, 511, 519] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part1, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part2 : List Erdos1011Row := [⟨[(69, (1 : Int)), (697, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(742, (1 : Int)), (17, (-1 : Int)), (19, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (748, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (780, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (908, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (910, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(142, (2 : Int)), (185, (2 : Int)), (268, (2 : Int)), (396, (2 : Int)), (622, (2 : Int)), (633, (2 : Int)), (646, (2 : Int)), (649, (2 : Int)), (653, (2 : Int)), (654, (4 : Int)), (681, (2 : Int)), (685, (2 : Int)), (693, (2 : Int)), (696, (2 : Int)), (697, (4 : Int)), (748, (2 : Int)), (772, (2 : Int)), (780, (4 : Int)), (782, (2 : Int)), (876, (2 : Int)), (900, (2 : Int)), (908, (4 : Int)), (910, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-2 : Int)⟩,
    ⟨[(142, (2 : Int)), (185, (1 : Int)), (268, (2 : Int)), (396, (2 : Int)), (622, (2 : Int)), (633, (1 : Int)), (646, (2 : Int)), (649, (1 : Int)), (653, (1 : Int)), (654, (4 : Int)), (681, (1 : Int)), (685, (1 : Int)), (693, (1 : Int)), (696, (1 : Int)), (697, (3 : Int)), (748, (2 : Int)), (772, (2 : Int)), (780, (4 : Int)), (782, (2 : Int)), (876, (2 : Int)), (900, (2 : Int)), (908, (4 : Int)), (910, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-7 : Int)⟩,
    ⟨[(142, (2 : Int)), (268, (2 : Int)), (396, (2 : Int)), (622, (2 : Int)), (646, (2 : Int)), (654, (4 : Int)), (697, (2 : Int)), (748, (2 : Int)), (772, (2 : Int)), (780, (4 : Int)), (782, (2 : Int)), (876, (2 : Int)), (900, (2 : Int)), (908, (4 : Int)), (910, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-12 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part2_eq : erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part2 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 471 85 2) [522, 529, 546, 547, 600, 601, 637, 639, 640, 659, 675, 676, 703, 704, 722, 723, 724, 730, 736, 893, 894, 895, 1035, 1036] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part2, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part3 : List Erdos1011Row := [⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part3_eq : erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part3 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 471 85 2) [1038, 1040] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part3, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a5l9_R471J85t2_sparse3 : List Erdos1011Row := (erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part0 ++ (erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part1 ++ (erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part2 ++ erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part3)))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_subset : ∀ r ∈ erdos1011LP_n41_s10a5l9_R471J85t2_sparse3, r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part0 ++ (erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part1 ++ (erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part2 ++ erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part3))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part2_sub r h
  exact erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_part3_sub r hr
#print axioms erdos1011LP_n41_s10a5l9_R471J85t2_sparse3_subset
end ProofLab.Erdos1011N41
