import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R1013J405t3_sparse15_part0 : List Erdos1011Row := [⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(8, (1 : Int)), (18, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(2, (1 : Int)), (9, (1 : Int)), (29, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(5, (1 : Int)), (6, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(14, (1 : Int)), (24, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(18, (1 : Int)), (28, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(27, (1 : Int)), (37, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(28, (1 : Int)), (38, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(25, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(37, (1 : Int)), (47, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(38, (1 : Int)), (48, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(46, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(47, (1 : Int)), (49, (1 : Int)), (79, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(48, (1 : Int)), (49, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(78, (1 : Int)), (79, (1 : Int)), (89, (1 : Int))], none, some (2 : Int)⟩,
    ⟨[(15, (1 : Int)), (134, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (140, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (142, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (166, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (172, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R1013J405t3_sparse15_part0_eq : erdos1011LP_n41_s10a5l7_R1013J405t3_sparse15_part0 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 1013 405 3) [5, 6, 14, 15, 26, 37, 40, 41, 67, 68, 75, 87, 88, 100, 108, 109, 119, 153, 161, 167, 168, 169, 172, 176] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R1013J405t3_sparse15_part0_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R1013J405t3_sparse15_part0, r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R1013J405t3_sparse15_part0_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a5l7_R1013J405t3_sparse15_part1 : List Erdos1011Row := [⟨[(13, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (505, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(516, (1 : Int)), (57, (-1 : Int)), (58, (-1 : Int)), (78, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (516, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (516, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (520, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (548, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (548, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (614, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (620, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(13, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(19, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (622, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (654, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(686, (1 : Int)), (13, (-1 : Int)), (16, (-1 : Int)), (19, (-1 : Int)), (36, (-1 : Int)), (39, (-1 : Int)), (69, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (686, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(134, (1 : Int)), (140, (1 : Int)), (142, (3 : Int)), (166, (1 : Int)), (172, (1 : Int)), (174, (3 : Int)), (505, (2 : Int)), (614, (1 : Int)), (620, (1 : Int)), (622, (3 : Int)), (654, (2 : Int)), (686, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-28 : Int)⟩,
    ⟨[(7, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a5l7_R1013J405t3_sparse15_part1_eq : erdos1011LP_n41_s10a5l7_R1013J405t3_sparse15_part1 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 1013 405 3) [178, 179, 180, 499, 505, 506, 507, 508, 528, 529, 572, 573, 640, 648, 654, 655, 656, 716, 731, 737, 1444, 1606, 1613] := by
  decide +kernel
theorem erdos1011LP_n41_s10a5l7_R1013J405t3_sparse15_part1_sub : ∀ r ∈ erdos1011LP_n41_s10a5l7_R1013J405t3_sparse15_part1, r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 := by
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R1013J405t3_sparse15_part1_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
def erdos1011LP_n41_s10a5l7_R1013J405t3_sparse15 : List Erdos1011Row := (erdos1011LP_n41_s10a5l7_R1013J405t3_sparse15_part0 ++ erdos1011LP_n41_s10a5l7_R1013J405t3_sparse15_part1)
set_option maxRecDepth 65536 in
theorem erdos1011LP_n41_s10a5l7_R1013J405t3_sparse15_subset : ∀ r ∈ erdos1011LP_n41_s10a5l7_R1013J405t3_sparse15, r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 := by
  intro r hr
  change r ∈ (erdos1011LP_n41_s10a5l7_R1013J405t3_sparse15_part0 ++ erdos1011LP_n41_s10a5l7_R1013J405t3_sparse15_part1) at hr
  rcases List.mem_append.mp hr with h | hr
  · exact erdos1011LP_n41_s10a5l7_R1013J405t3_sparse15_part0_sub r h
  exact erdos1011LP_n41_s10a5l7_R1013J405t3_sparse15_part1_sub r hr
#print axioms erdos1011LP_n41_s10a5l7_R1013J405t3_sparse15_subset
end ProofLab.Erdos1011N41
