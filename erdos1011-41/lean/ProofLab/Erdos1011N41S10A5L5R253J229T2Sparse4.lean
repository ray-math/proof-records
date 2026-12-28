import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J229t2_sparse4_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(8, (1 : Int)), (9, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (29, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(35, (1 : Int)), (45, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(58, (1 : Int)), (59, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(68, (1 : Int)), (69, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (45, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (56, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (16 : Int)⟩,
    ⟨[(13, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (366, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (374, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J229t2_sparse4_part0_eq : erdos1011LP_n41_s10a5l5_R253J229t2_sparse4_part0 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 229 2) [0, 15, 35, 38, 39, 40, 64, 84, 85, 86, 87, 115, 118, 119, 150, 542, 543, 544, 548, 550, 1088, 1089, 1090, 1092] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J229t2_sparse4_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J229t2_sparse4_part0, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J229t2_sparse4_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l5_R253J229t2_sparse4_part1 : List Erdos1011Row := [⟨[(630, (1 : Int)), (14, (-1 : Int)), (19, (-1 : Int)), (49, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (630, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(868, (1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(878, (1 : Int)), (13, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (38, (-1 : Int)), (39, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (878, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (884, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (886, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(366, (2 : Int)), (374, (2 : Int)), (622, (2 : Int)), (630, (2 : Int)), (876, (2 : Int)), (878, (4 : Int)), (884, (2 : Int)), (886, (4 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-26 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l5_R253J229t2_sparse4_part1_eq : erdos1011LP_n41_s10a5l5_R253J229t2_sparse4_part1 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 229 2) [1093, 1095, 1096, 1616, 1638, 1639, 1640, 1648, 1651, 1654, 1657, 1658, 1660, 1665, 2246, 2384, 2385, 2386, 2390, 2391, 2392] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l5_R253J229t2_sparse4_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J229t2_sparse4_part1, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R253J229t2_sparse4_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a5l5_R253J229t2_sparse4 : List Erdos1011Row := (erdos1011LP_n41_s10a5l5_R253J229t2_sparse4_part0 ++ erdos1011LP_n41_s10a5l5_R253J229t2_sparse4_part1)
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l5_R253J229t2_sparse4_subset : ∀ r ∈ erdos1011LP_n41_s10a5l5_R253J229t2_sparse4, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 229 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l5_R253J229t2_sparse4_part0 ++ erdos1011LP_n41_s10a5l5_R253J229t2_sparse4_part1) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l5_R253J229t2_sparse4_part0_sub r h
  exact erdos1011LP_n41_s10a5l5_R253J229t2_sparse4_part1_sub r hr
#print axioms erdos1011LP_n41_s10a5l5_R253J229t2_sparse4_subset
end ProofLab.Erdos1011N41
