import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (7, (1 : Int)), (27, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (7, (1 : Int)), (37, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (45, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (56, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (14 : Int)⟩,
    ⟨[(57, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(57, (1 : Int)), (69, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (69, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(59, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(59, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part0_eq : erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part0 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 239 101 2) [0, 1, 3, 5, 12, 15, 18, 36, 38, 39, 64, 67, 85, 86, 125, 129, 130, 133, 135, 136, 538, 539, 540, 688] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part0, r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part1 : List Erdos1011Row := [⟨[(28, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(632, (1 : Int)), (24, (-1 : Int)), (29, (-1 : Int)), (49, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (632, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(644, (1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (742, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part1_eq : erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part1 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 239 101 2) [746, 751, 793, 794, 1160, 1164, 1165, 1166, 1167, 1169, 1171, 1317, 1319, 1372, 1377, 1387, 1388, 1420, 1421, 1773, 1774, 1788, 1790, 1810] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part1, r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part2 : List Erdos1011Row := [⟨[(18, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part2_eq : erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part2 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 239 101 2) [1811, 1813, 1814, 1855, 1857, 1909, 1910, 1915, 1945, 1946, 1949, 2003, 2004, 2022, 2025, 2044, 2047, 2060, 2063, 2116, 2117, 2119, 2142, 2149] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part2, r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part3 : List Erdos1011Row := [⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(1014, (1 : Int)), (14, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(374, (2 : Int)), (457, (2 : Int)), (472, (2 : Int)), (500, (2 : Int)), (630, (2 : Int)), (713, (2 : Int)), (728, (2 : Int)), (756, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (886, (4 : Int)), (905, (2 : Int)), (920, (2 : Int)), (937, (2 : Int)), (952, (2 : Int)), (965, (2 : Int)), (968, (2 : Int)), (969, (4 : Int)), (980, (2 : Int)), (984, (4 : Int)), (996, (2 : Int)), (1012, (4 : Int)), (1014, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-2 : Int)⟩,
    ⟨[(374, (2 : Int)), (500, (2 : Int)), (630, (2 : Int)), (756, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (886, (4 : Int)), (969, (2 : Int)), (984, (2 : Int)), (996, (2 : Int)), (1012, (4 : Int)), (1014, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-20 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part3_eq : erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part3 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 239 101 2) [2154, 2156, 2219, 2221, 2222, 2223, 2224, 2225, 2227, 2232, 2714, 2716, 2854, 2855, 2856, 2858, 2859] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part3, r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part0 ++ (erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part1 ++ (erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part2 ++ erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part3)))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4, r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part0 ++ (erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part1 ++ (erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part2 ++ erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part3))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part2_sub r h
  exact erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_part3_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R239J101t2_sparse4_subset
end ProofLab.Erdos1011N41
