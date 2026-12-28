import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part0 : List Erdos1011Row := [⟨[(2, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(4, (1 : Int)), (5, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (6, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(13, (1 : Int)), (14, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(15, (1 : Int)), (16, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(24, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int)), (35, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(25, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(35, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (46, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(57, (1 : Int)), (67, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (3, (1 : Int)), (4, (1 : Int)), (5, (1 : Int)), (6, (1 : Int)), (7, (1 : Int)), (8, (1 : Int)), (9, (1 : Int)), (13, (1 : Int)), (14, (1 : Int)), (15, (1 : Int)), (16, (1 : Int)), (17, (1 : Int)), (18, (1 : Int)), (19, (1 : Int)), (24, (1 : Int)), (25, (1 : Int)), (26, (1 : Int)), (27, (1 : Int)), (28, (1 : Int)), (29, (1 : Int)), (35, (1 : Int)), (36, (1 : Int)), (37, (1 : Int)), (38, (1 : Int)), (39, (1 : Int)), (46, (1 : Int)), (47, (1 : Int)), (48, (1 : Int)), (49, (1 : Int)), (57, (1 : Int)), (58, (1 : Int)), (59, (1 : Int)), (67, (1 : Int)), (68, (1 : Int)), (69, (1 : Int)), (78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (12 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part0_eq : erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part0 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 255 149 2) [0, 1, 5, 8, 21, 26, 39, 40, 43, 49, 54, 64, 65, 75, 85, 86, 87, 110, 120, 121, 122, 123, 498, 500] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part0, r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part1 : List Erdos1011Row := [⟨[(9, (1 : Int)), (613, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (616, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (628, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(49, (1 : Int)), (761, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(9, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(872, (1 : Int)), (28, (-1 : Int)), (29, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(884, (1 : Int)), (48, (-1 : Int)), (49, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (889, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (900, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (932, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1013, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(28, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part1_eq : erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part1 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 255 149 2) [634, 638, 654, 823, 825, 961, 964, 965, 967, 979, 980, 996, 1027, 1029, 1033, 1034, 1098, 1099, 1190, 1193, 1237, 1240, 1259, 1262] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part1, r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part2 : List Erdos1011Row := [⟨[(28, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1017, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(505, (2 : Int)), (761, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (889, (2 : Int)), (900, (2 : Int)), (932, (2 : Int)), (1001, (2 : Int)), (1013, (2 : Int)), (1016, (2 : Int)), (1017, (4 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-12 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part2_eq : erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part2 = erdos1011LPSelectRows (preColourRows 10 7 6 71 19 1 255 149 2) [1275, 1278, 1573, 1713, 1714, 1716, 1718] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part2_sub : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part2, r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part2_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4 : List Erdos1011Row := (erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part0 ++ (erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part1 ++ erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part2))
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_subset : ∀ r ∈ erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4, r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 2 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part0 ++ (erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part1 ++ erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part2)) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part0_sub r h
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part1_sub r h
  exact erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_part2_sub r hr
#print axioms erdos1011LP_n41_s10a6l7edge_R255J149t2_sparse4_subset
end ProofLab.Erdos1011N41
