import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (69, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(59, (1 : Int)), (68, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(59, (1 : Int)), (78, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(68, (1 : Int)), (79, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(69, (1 : Int)), (78, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part0_eq : erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part0 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 229 2) [0, 3, 8, 15, 39, 40, 64, 85, 86, 87, 133, 136, 137, 139, 140, 532, 534, 538, 539, 540, 1047, 1052, 1159, 1164] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part0, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part1 : List Erdos1011Row := [⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (632, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(644, (1 : Int)), (59, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (644, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(676, (1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (841, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(878, (1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(886, (1 : Int)), (14, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part1_eq : erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part1 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 229 2) [1166, 1169, 1171, 1172, 1228, 1676, 1678, 1769, 1770, 1788, 1789, 1798, 1799, 1800, 1801, 1803, 1804, 1806, 1808, 1809, 1810, 1812, 1813, 1814] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part1, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part2 : List Erdos1011Row := [⟨[(89, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (969, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(366, (2 : Int)), (374, (2 : Int)), (585, (2 : Int)), (622, (2 : Int)), (630, (2 : Int)), (841, (2 : Int)), (876, (2 : Int)), (878, (4 : Int)), (884, (2 : Int)), (886, (4 : Int)), (969, (2 : Int)), (1033, (2 : Int)), (1065, (2 : Int)), (1093, (2 : Int)), (1094, (2 : Int)), (1096, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-10 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part2_eq : erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part2 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 253 229 2) [1815, 2063, 2065, 2295, 2299, 2301, 2441, 2443, 2551, 2554, 2559, 2561, 2583, 2586, 2716, 2854, 2855, 2856, 2857, 2859, 2860, 2861, 2862, 2863] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part2, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4 : List Erdos1011Row := (erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part1 ++ erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part2))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_subset : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4, r ∈ erdos1011LPRows 10 5 6 71 19 2 253 229 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part0 ++ (erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part1 ++ erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part2)) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part1_sub r h
  exact erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_part2_sub r hr
#print axioms erdos1011LP_n41_s10a6l5star_R253J229t2_sparse4_subset
end ProofLab.Erdos1011N41
