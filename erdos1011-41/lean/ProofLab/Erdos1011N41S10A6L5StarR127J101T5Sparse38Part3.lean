import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part12 : List Erdos1011Row := [⟨[(29, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part12_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part12 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [2296, 2320, 2403, 2414, 2425, 2441, 2452, 2468, 2484, 2511, 2538, 2554] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part12_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part12, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part12_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part13 : List Erdos1011Row := [⟨[(69, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(329, (2 : Int)), (457, (2 : Int)), (486, (1 : Int)), (492, (1 : Int)), (500, (1 : Int)), (521, (2 : Int)), (553, (2 : Int)), (581, (2 : Int)), (584, (2 : Int)), (585, (4 : Int)), (713, (2 : Int)), (742, (1 : Int)), (748, (1 : Int)), (756, (1 : Int)), (777, (2 : Int)), (809, (2 : Int)), (837, (2 : Int)), (840, (2 : Int)), (841, (4 : Int)), (870, (1 : Int)), (876, (1 : Int)), (884, (1 : Int)), (905, (2 : Int)), (937, (2 : Int)), (965, (2 : Int)), (968, (2 : Int)), (969, (4 : Int)), (998, (3 : Int)), (1001, (2 : Int)), (1004, (3 : Int)), (1012, (3 : Int)), (1029, (2 : Int)), (1032, (2 : Int)), (1033, (4 : Int)), (1061, (2 : Int)), (1064, (2 : Int)), (1065, (4 : Int)), (1092, (2 : Int)), (1093, (4 : Int)), (1096, (4 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (38 : Int)⟩,
    ⟨[(329, (1 : Int)), (457, (1 : Int)), (486, (1 : Int)), (492, (1 : Int)), (500, (1 : Int)), (521, (1 : Int)), (553, (1 : Int)), (581, (1 : Int)), (584, (1 : Int)), (585, (3 : Int)), (713, (1 : Int)), (742, (1 : Int)), (748, (1 : Int)), (756, (1 : Int)), (777, (1 : Int)), (809, (1 : Int)), (837, (1 : Int)), (840, (1 : Int)), (841, (3 : Int)), (870, (1 : Int)), (876, (1 : Int)), (884, (1 : Int)), (905, (1 : Int)), (937, (1 : Int)), (965, (1 : Int)), (968, (1 : Int)), (969, (3 : Int)), (998, (3 : Int)), (1001, (1 : Int)), (1004, (3 : Int)), (1012, (3 : Int)), (1029, (1 : Int)), (1032, (1 : Int)), (1033, (3 : Int)), (1061, (1 : Int)), (1064, (1 : Int)), (1065, (3 : Int)), (1092, (1 : Int)), (1093, (3 : Int)), (1096, (3 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (14 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(4, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part13_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part13 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [2570, 2586, 2602, 2735, 2736, 2854, 2855, 2856, 2857, 2858, 2859] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part13_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part13, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part13_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part14 : List Erdos1011Row := [⟨[(1261, (1 : Int)), (237, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1293, (1 : Int)), (269, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1325, (1 : Int)), (301, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1326, (1 : Int)), (302, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1334, (1 : Int)), (310, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1350, (1 : Int)), (326, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1356, (1 : Int)), (332, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1357, (1 : Int)), (333, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1358, (1 : Int)), (334, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1366, (1 : Int)), (342, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1389, (1 : Int)), (365, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1421, (1 : Int)), (397, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part14_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part14 = erdos1011LPSelectRows (coverPreRows 10 5 127 5 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 127)) [7, 18, 29, 30, 32, 36, 39, 40, 41, 43, 51, 62] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part14_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part14, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part14_eq] at hr
  apply cover_into_rows (k := 3)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part15 : List Erdos1011Row := [⟨[(1446, (1 : Int)), (422, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1453, (1 : Int)), (429, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1454, (1 : Int)), (430, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1462, (1 : Int)), (438, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1478, (1 : Int)), (454, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1484, (1 : Int)), (460, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1485, (1 : Int)), (461, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1486, (1 : Int)), (462, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1494, (1 : Int)), (470, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1517, (1 : Int)), (493, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1549, (1 : Int)), (525, (1 : Int))], none, some (1 : Int)⟩,
    ⟨[(1574, (1 : Int)), (550, (1 : Int))], none, some (1 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part15_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part15 = erdos1011LPSelectRows (coverPreRows 10 5 127 5 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 127)) [69, 73, 74, 76, 80, 83, 84, 85, 87, 95, 106, 113] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part15_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part15, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part15_eq] at hr
  apply cover_into_rows (k := 3)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part12_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part13_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part14_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse38_part15_sub
end ProofLab.Erdos1011N41
