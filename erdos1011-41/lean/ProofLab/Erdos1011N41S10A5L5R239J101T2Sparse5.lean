import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (7, (1 : Int)), (37, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(3, (1 : Int)), (9, (1 : Int)), (39, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(15, (1 : Int)), (17, (1 : Int)), (57, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(28, (1 : Int)), (38, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(29, (1 : Int)), (39, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(18, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part0_eq : erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part0 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 239 101 2) [0, 5, 15, 18, 20, 36, 39, 55, 64, 67, 68, 69, 85, 86, 549, 550, 698, 756, 761, 804, 805, 1000, 1001, 1005] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part0, r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part1 : List Erdos1011Row := [⟨[(68, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(580, (1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part1_eq : erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part1 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 239 101 2) [1006, 1008, 1027, 1028, 1032, 1033, 1034, 1035, 1076, 1094, 1095, 1244, 1249, 1250, 1307, 1308, 1349, 1350, 1623, 1625, 1638, 1639, 1660, 1661] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part1, r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part2 : List Erdos1011Row := [⟨[(19, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(1014, (1 : Int)), (14, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(374, (2 : Int)), (457, (2 : Int)), (472, (2 : Int)), (500, (2 : Int)), (630, (2 : Int)), (713, (2 : Int)), (728, (2 : Int)), (756, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (886, (4 : Int)), (905, (2 : Int)), (920, (2 : Int)), (937, (2 : Int)), (952, (2 : Int)), (965, (2 : Int)), (968, (2 : Int)), (980, (2 : Int)), (996, (2 : Int)), (1012, (4 : Int)), (1014, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-10 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part2_eq : erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part2 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 239 101 2) [1662, 1663, 1702, 1764, 1765, 1795, 1859, 1871, 1872, 1897, 1899, 1918, 1919, 1924, 1925, 1991, 1992, 1993, 1995, 1996, 1997, 2000, 2005, 2244] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part2, r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part3 : List Erdos1011Row := [⟨[(374, (2 : Int)), (457, (1 : Int)), (472, (1 : Int)), (500, (2 : Int)), (630, (2 : Int)), (713, (1 : Int)), (728, (1 : Int)), (756, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (886, (4 : Int)), (905, (1 : Int)), (920, (1 : Int)), (937, (1 : Int)), (952, (1 : Int)), (965, (1 : Int)), (968, (1 : Int)), (980, (1 : Int)), (996, (2 : Int)), (1012, (4 : Int)), (1014, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-17 : Int)⟩,
    ⟨[(374, (2 : Int)), (500, (2 : Int)), (630, (2 : Int)), (756, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (886, (4 : Int)), (996, (2 : Int)), (1012, (4 : Int)), (1014, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-24 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part3_eq : erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part3 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 239 101 2) [2245, 2246, 2384, 2385, 2386, 2387, 2388, 2389] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part3, r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a5l5_R239J101t2_sparse5 : List Erdos1011Row := (erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part0 ++ (erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part1 ++ (erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part2 ++ erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part3)))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R239J101t2_sparse5, r ∈ erdos1011LPRows 10 5 5 71 21 0 239 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part0 ++ (erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part1 ++ (erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part2 ++ erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part3))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part2_sub r h
  exact erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_part3_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R239J101t2_sparse5_subset
end ProofLab.Erdos1011N41
