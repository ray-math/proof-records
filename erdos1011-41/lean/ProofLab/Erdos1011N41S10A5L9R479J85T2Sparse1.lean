import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part0 : List Erdos1011Row := [⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(8, (1 : Int)), (18, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (7, (1 : Int)), (37, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(7, (1 : Int)), (8, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int)), (14, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (18, (1 : Int)), (48, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(16, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(27, (1 : Int)), (28, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (38, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(47, (1 : Int)), (48, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (12 : Int)⟩,
    ⟨[(2, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(24, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (185, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(616, (1 : Int)), (29, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (633, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part0_eq : erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part0 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 479 85 2) [1, 6, 18, 33, 43, 52, 58, 82, 87, 95, 107, 120, 199, 200, 201, 202, 203, 204, 368, 372, 405, 407, 416, 417] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part0, r ∈ erdos1011LPRows 10 9 5 71 21 0 479 85 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part1 : List Erdos1011Row := [⟨[(59, (1 : Int)), (646, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (649, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (681, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int)), (693, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (693, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (693, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (693, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (693, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (696, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (697, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (697, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (772, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part1_eq : erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part1 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 479 85 2) [418, 425, 426, 427, 428, 431, 432, 465, 467, 492, 494, 495, 496, 497, 507, 508, 509, 510, 511, 516, 519, 599, 600, 601] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part1, r ∈ erdos1011LPRows 10 9 5 71 21 0 479 85 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part2 : List Erdos1011Row := [⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(185, (2 : Int)), (633, (2 : Int)), (646, (2 : Int)), (649, (2 : Int)), (652, (2 : Int)), (681, (2 : Int)), (693, (2 : Int)), (696, (2 : Int)), (697, (4 : Int)), (772, (2 : Int)), (900, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-16 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part2_eq : erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part2 = erdos1011LPSelectRows (preColourRows 10 9 5 71 21 0 479 85 2) [703, 705, 893] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part2, r ∈ erdos1011LPRows 10 9 5 71 21 0 479 85 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a5l9_R479J85t2_sparse1 : List Erdos1011Row := (erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part0 ++ (erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part1 ++ erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part2))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_subset : ∀ r ∈ erdos1011LP_n41_s10a5l9_R479J85t2_sparse1, r ∈ erdos1011LPRows 10 9 5 71 21 0 479 85 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part0 ++ (erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part1 ++ erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part2)) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part1_sub r h
  exact erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_part2_sub r hr
#print axioms erdos1011LP_n41_s10a5l9_R479J85t2_sparse1_subset
end ProofLab.Erdos1011N41
