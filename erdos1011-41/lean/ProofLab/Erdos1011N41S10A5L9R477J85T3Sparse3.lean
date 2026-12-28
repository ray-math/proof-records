import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (8, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (28, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(38, (1 : Int)), (48, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (48, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(68, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (12 : Int)⟩,
    ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part0_eq : erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part0 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 477 85 3) [0, 1, 5, 8, 15, 33, 36, 64, 82, 88, 94, 100, 107, 116, 120, 161, 162, 199, 201, 202, 203, 204, 254, 255] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part0, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part1 : List Erdos1011Row := [⟨[(15, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (390, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(436, (1 : Int)), (46, (-1 : Int)), (48, (-1 : Int)), (68, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (693, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (693, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (693, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part1_eq : erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part1 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 477 85 3) [310, 311, 349, 368, 369, 372, 385, 386, 405, 407, 425, 426, 427, 431, 433, 443, 444, 445, 446, 465, 467, 494, 496, 497] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part1, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part2 : List Erdos1011Row := [⟨[(14, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (694, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (697, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (697, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (774, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part2_eq : erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part2 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 477 85 3) [499, 500, 503, 508, 510, 511, 516, 519, 530, 531, 601, 610, 611, 613, 614, 615, 666, 668, 703, 704, 708, 709, 710, 712] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part2, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part3 : List Erdos1011Row := [⟨[(142, (1 : Int)), (185, (2 : Int)), (262, (1 : Int)), (390, (1 : Int)), (622, (1 : Int)), (633, (2 : Int)), (649, (2 : Int)), (652, (1 : Int)), (654, (3 : Int)), (681, (2 : Int)), (693, (2 : Int)), (694, (2 : Int)), (696, (2 : Int)), (697, (4 : Int)), (742, (1 : Int)), (772, (1 : Int)), (774, (3 : Int)), (870, (1 : Int)), (900, (1 : Int)), (902, (3 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-10 : Int)⟩,
    ⟨[(185, (2 : Int)), (633, (2 : Int)), (649, (2 : Int)), (654, (2 : Int)), (681, (2 : Int)), (693, (2 : Int)), (694, (2 : Int)), (696, (2 : Int)), (697, (4 : Int)), (774, (2 : Int)), (902, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-10 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part3_eq : erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part3 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 477 85 3) [914, 935, 1035, 1036, 1038, 1040] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part3, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a5l9_R477J85t3_sparse3 : List Erdos1011Row := (erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part0 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part1 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part2 ++ erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part3)))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_subset : ∀ r ∈ erdos1011LP_n41_s10a5l9_R477J85t3_sparse3, r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part0 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part1 ++ (erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part2 ++ erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part3))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part2_sub r h
  exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_part3_sub r hr
#print axioms erdos1011LP_n41_s10a5l9_R477J85t3_sparse3_subset
end ProofLab.Erdos1011N41
