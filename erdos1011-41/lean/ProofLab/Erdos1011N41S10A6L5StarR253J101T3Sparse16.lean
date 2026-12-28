import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int)), (45, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(45, (1 : Int)), (47, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(57, (1 : Int)), (89, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(67, (1 : Int)), (89, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part0_eq : erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part0 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 3) [0, 1, 5, 15, 36, 39, 49, 64, 67, 86, 101, 131, 132, 138, 533, 534, 539, 540, 691, 761, 762, 1159, 1160, 1164] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part0, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part1 : List Erdos1011Row := [⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (645, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (648, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (692, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(869, (1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(870, (1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part1_eq : erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part1 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 3) [1165, 1172, 1175, 1183, 1193, 1194, 1269, 1320, 1387, 1388, 1768, 1772, 1775, 1788, 1800, 1803, 1807, 1808, 1810, 1812, 1813, 1814, 2021, 2028] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part1, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part2 : List Erdos1011Row := [⟨[(15, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(366, (2 : Int)), (374, (2 : Int)), (457, (2 : Int)), (486, (2 : Int)), (622, (2 : Int)), (630, (2 : Int)), (713, (2 : Int)), (742, (2 : Int)), (876, (2 : Int)), (878, (4 : Int)), (884, (2 : Int)), (886, (4 : Int)), (905, (2 : Int)), (937, (2 : Int)), (965, (2 : Int)), (966, (2 : Int)), (968, (2 : Int)), (969, (4 : Int)), (996, (2 : Int)), (998, (4 : Int)), (1006, (2 : Int)), (1014, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-6 : Int)⟩,
    ⟨[(366, (1 : Int)), (374, (1 : Int)), (457, (2 : Int)), (486, (1 : Int)), (622, (1 : Int)), (630, (1 : Int)), (713, (2 : Int)), (742, (1 : Int)), (876, (1 : Int)), (878, (3 : Int)), (884, (1 : Int)), (886, (3 : Int)), (905, (2 : Int)), (937, (2 : Int)), (965, (2 : Int)), (966, (2 : Int)), (968, (2 : Int)), (969, (4 : Int)), (996, (1 : Int)), (998, (3 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-10 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part2_eq : erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part2 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 101 3) [2030, 2031, 2046, 2048, 2055, 2064, 2154, 2156, 2167, 2168, 2169, 2211, 2230, 2714, 2735, 2854, 2855, 2856, 2857, 2858, 2859] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part2, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part1 ++ erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part2))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part1 ++ erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part2)) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part1_sub r h
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_part2_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J101t3_sparse16_subset
end ProofLab.Erdos1011N41
