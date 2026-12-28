import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part0 : List Erdos1011Row := [⟨[(6, (1 : Int)), (16, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (8, (1 : Int)), (28, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (8, (1 : Int)), (58, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(7, (1 : Int)), (8, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int)), (28, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(56, (1 : Int)), (58, (1 : Int)), (68, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(57, (1 : Int)), (58, (1 : Int)), (78, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int)), (110, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (118, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (329, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (358, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part0_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part0 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [4, 8, 13, 15, 28, 33, 64, 80, 85, 86, 87, 111, 113, 160, 163, 350, 351, 457, 458, 460, 528, 797, 801, 1082] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part0, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part1 : List Erdos1011Row := [⟨[(13, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (809, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (837, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (838, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (840, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (868, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(878, (1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(886, (1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part1_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part1 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [1088, 1089, 1090, 1092, 1094, 1095, 1096, 1244, 1249, 1395, 1398, 1494, 1571, 1573, 1574, 1587, 1590, 1617, 1623, 1624, 1625, 1648, 1652, 1659] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part1, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part2 : List Erdos1011Row := [⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(110, (1 : Int)), (118, (1 : Int)), (329, (2 : Int)), (358, (1 : Int)), (620, (1 : Int)), (622, (3 : Int)), (628, (1 : Int)), (630, (3 : Int)), (713, (2 : Int)), (777, (2 : Int)), (809, (2 : Int)), (837, (2 : Int)), (838, (2 : Int)), (840, (2 : Int)), (868, (1 : Int)), (870, (3 : Int)), (878, (2 : Int)), (886, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-20 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part2_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part2 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 509 229 3) [1663, 2223, 2384, 2385, 2386, 2387, 2388, 2389, 2390, 2391, 2392, 2393] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part2, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part3 : List Erdos1011Row := [⟨[(1294, (1 : Int)), (270, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1518, (1 : Int)), (494, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part3_eq : erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part3 = erdos1011LPSelectRows (coverPreRows 10 5 509 3 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 509)) [17, 38] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part3_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part3, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part3_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a5l5_R509J229t3_sparse13 : List Erdos1011Row := (erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part0 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part1 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part2 ++ erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part3)))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R509J229t3_sparse13, r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part0 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part1 ++ (erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part2 ++ erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part3))) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part1_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part2_sub r h
  exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_part3_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R509J229t3_sparse13_subset
end ProofLab.Erdos1011N41
