import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part0 : List Erdos1011Row := [⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (7, (1 : Int)), (27, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(3, (1 : Int)), (7, (1 : Int)), (37, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(13, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(57, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(18, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (500, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (652, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (676, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (684, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (713, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part0_eq : erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part0 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 239 101 2) [3, 8, 12, 18, 36, 39, 64, 67, 129, 132, 539, 540, 688, 691, 747, 794, 795, 1164, 1193, 1195, 1229, 1250, 1251, 1314] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part0, r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part1 : List Erdos1011Row := [⟨[(45, (1 : Int)), (728, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (756, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (920, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (937, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (952, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (965, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (968, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(45, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(46, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part1_eq : erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part1 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 239 101 2) [1373, 1420, 1421, 1773, 1788, 1810, 1812, 1815, 1851, 1911, 1945, 2005, 2021, 2044, 2056, 2059, 2112, 2141, 2142, 2143, 2144, 2154, 2155, 2219] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part1, r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part2 : List Erdos1011Row := [⟨[(49, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(1014, (1 : Int)), (14, (-1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (47, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(374, (2 : Int)), (457, (2 : Int)), (472, (2 : Int)), (500, (2 : Int)), (630, (2 : Int)), (713, (2 : Int)), (728, (2 : Int)), (756, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (886, (4 : Int)), (905, (2 : Int)), (920, (2 : Int)), (937, (2 : Int)), (952, (2 : Int)), (965, (2 : Int)), (968, (2 : Int)), (969, (4 : Int)), (980, (2 : Int)), (984, (4 : Int)), (996, (2 : Int)), (1012, (4 : Int)), (1014, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-2 : Int)⟩,
    ⟨[(374, (2 : Int)), (500, (2 : Int)), (630, (2 : Int)), (756, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (886, (4 : Int)), (969, (2 : Int)), (984, (2 : Int)), (996, (2 : Int)), (1012, (4 : Int)), (1014, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-20 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part2_eq : erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part2 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 239 101 2) [2221, 2224, 2225, 2227, 2714, 2716, 2855, 2856, 2858, 2859] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part2, r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part0 ++ (erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part1 ++ erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part2))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7, r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part0 ++ (erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part1 ++ erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part2)) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part1_sub r h
  exact erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_part2_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_subset
end ProofLab.Erdos1011N41
