import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (-1 : Int)), (5, (-1 : Int)), (6, (-1 : Int)), (7, (-1 : Int)), (8, (-1 : Int)), (25, (-1 : Int)), (26, (-1 : Int)), (27, (-1 : Int)), (28, (-1 : Int)), (56, (-1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (67, (-1 : Int)), (68, (-1 : Int)), (78, (-1 : Int))], none, some (-1 : Int)⟩,
    ⟨[(27, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (521, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part0_eq : erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part0 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 229 2) [0, 8, 15, 64, 85, 86, 87, 120, 462, 542, 543, 544, 548, 549, 698, 701, 849, 854, 943, 946, 1001, 1006, 1007, 1011] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part0, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part1 : List Erdos1011Row := [⟨[(68, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (580, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (581, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (584, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(613, (1 : Int)), (9, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part1_eq : erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part1 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 229 2) [1013, 1014, 1019, 1022, 1028, 1029, 1041, 1044, 1071, 1090, 1094, 1095, 1096, 1244, 1249, 1395, 1401, 1489, 1494, 1565, 1573, 1574, 1575, 1592] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part1, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part2 : List Erdos1011Row := [⟨[(79, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(878, (1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(886, (1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (966, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part2_eq : erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part2 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 229 2) [1593, 1638, 1640, 1648, 1649, 1651, 1652, 1653, 1654, 1656, 1657, 1659, 1661, 1662, 1663, 1664, 1665, 1702, 1705, 1707, 1796, 1872, 1880, 1881] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part2, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part3 : List Erdos1011Row := [⟨[(29, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1030, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(329, (2 : Int)), (366, (2 : Int)), (374, (2 : Int)), (457, (2 : Int)), (521, (2 : Int)), (553, (2 : Int)), (581, (2 : Int)), (582, (2 : Int)), (584, (2 : Int)), (622, (2 : Int)), (630, (2 : Int)), (713, (2 : Int)), (777, (2 : Int)), (809, (2 : Int)), (837, (2 : Int)), (838, (2 : Int)), (840, (2 : Int)), (876, (2 : Int)), (878, (4 : Int)), (884, (2 : Int)), (886, (4 : Int)), (905, (2 : Int)), (937, (2 : Int)), (965, (2 : Int)), (966, (2 : Int)), (968, (2 : Int)), (1001, (2 : Int)), (1029, (2 : Int)), (1030, (2 : Int)), (1032, (2 : Int)), (1061, (2 : Int)), (1062, (2 : Int)), (1064, (2 : Int)), (1092, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (16 : Int)⟩,
    ⟨[(329, (1 : Int)), (366, (2 : Int)), (374, (2 : Int)), (457, (1 : Int)), (521, (1 : Int)), (553, (1 : Int)), (581, (1 : Int)), (582, (1 : Int)), (584, (1 : Int)), (622, (2 : Int)), (630, (2 : Int)), (713, (1 : Int)), (777, (1 : Int)), (809, (1 : Int)), (837, (1 : Int)), (838, (1 : Int)), (840, (1 : Int)), (876, (2 : Int)), (878, (4 : Int)), (884, (2 : Int)), (886, (4 : Int)), (905, (1 : Int)), (937, (1 : Int)), (965, (1 : Int)), (966, (1 : Int)), (968, (1 : Int)), (1001, (1 : Int)), (1029, (1 : Int)), (1030, (1 : Int)), (1032, (1 : Int)), (1061, (1 : Int)), (1062, (1 : Int)), (1064, (1 : Int)), (1092, (1 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-5 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part3_eq : erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part3 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 229 2) [1894, 1899, 1952, 2028, 2036, 2037, 2050, 2053, 2090, 2098, 2099, 2112, 2115, 2145, 2150, 2244, 2245, 2384, 2385, 2386, 2387, 2388, 2389, 2390] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part3, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part3_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part4 : List Erdos1011Row := [⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part4_eq : erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part4 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 229 2) [2391, 2392, 2393] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part4_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part4, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part4_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a5l5_R253J229t2_sparse2 : List Erdos1011Row := (erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part0 ++ (erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part1 ++ (erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part2 ++ (erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part3 ++ erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part4))))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J229t2_sparse2, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part0 ++ (erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part1 ++ (erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part2 ++ (erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part3 ++ erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part4)))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part2_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part3_sub r h
  exact erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_part4_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R253J229t2_sparse2_subset
end ProofLab.Erdos1011N41
