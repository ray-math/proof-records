import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(78, (1 : Int)), (494, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (502, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (677, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(37, (1 : Int)), (750, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (758, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(777, (1 : Int)), (2, (-1 : Int)), (5, (-1 : Int)), (7, (-1 : Int)), (9, (-1 : Int)), (25, (-1 : Int)), (27, (-1 : Int)), (29, (-1 : Int)), (57, (-1 : Int)), (59, (-1 : Int)), (79, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (777, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part0_eq : erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part0 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 125 101 2) [0, 3, 15, 36, 39, 64, 85, 86, 791, 797, 1052, 1233, 1415, 1425, 1461, 1464, 1465, 1467, 1468, 1469, 1470, 1471, 1668, 1669] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part0, r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part1 : List Erdos1011Row := [⟨[(27, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part1_eq : erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part1 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 125 101 2) [1672, 1673, 1675, 1676, 1677, 1679, 1804, 1814, 2055, 2191, 2209, 2214, 2219, 2228, 2231, 2295, 2437, 2439, 2440, 2546, 2550, 2553, 2559, 2582] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part1, r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part2 : List Erdos1011Row := [⟨[(494, (2 : Int)), (502, (2 : Int)), (585, (2 : Int)), (750, (2 : Int)), (758, (2 : Int)), (841, (2 : Int)), (878, (2 : Int)), (886, (2 : Int)), (969, (2 : Int)), (1004, (2 : Int)), (1006, (4 : Int)), (1012, (2 : Int)), (1014, (4 : Int)), (1033, (2 : Int)), (1065, (2 : Int)), (1093, (2 : Int)), (1094, (2 : Int)), (1096, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-8 : Int)⟩,
    ⟨[(494, (2 : Int)), (502, (2 : Int)), (585, (1 : Int)), (750, (2 : Int)), (758, (2 : Int)), (841, (1 : Int)), (878, (2 : Int)), (886, (2 : Int)), (969, (1 : Int)), (1004, (2 : Int)), (1006, (4 : Int)), (1012, (2 : Int)), (1014, (4 : Int)), (1033, (1 : Int)), (1065, (1 : Int)), (1093, (1 : Int)), (1094, (1 : Int)), (1096, (1 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-12 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part2_eq : erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part2 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 125 101 2) [2758, 2759, 2854, 2855, 2856, 2858] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part2, r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part0 ++ (erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part1 ++ erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part2))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7, r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part0 ++ (erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part1 ++ erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part2)) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part1_sub r h
  exact erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_part2_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R125J101t2_sparse7_subset
end ProofLab.Erdos1011N41
