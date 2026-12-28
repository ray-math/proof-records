import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part12 : List Erdos1011Row := [⟨[(15, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (982, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1001, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(38, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(39, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1004, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1005, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1006, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part12_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part12 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [2096, 2122, 2165, 2166, 2170, 2185, 2191, 2192, 2193, 2195, 2197, 2217] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part12_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part12, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part12_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part13 : List Erdos1011Row := [⟨[(47, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(48, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1029, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1061, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part13_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part13 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [2219, 2220, 2222, 2224, 2226, 2256, 2260, 2280, 2296, 2315, 2399, 2402] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part13_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part13, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part13_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part14 : List Erdos1011Row := [⟨[(16, (1 : Int)), (1062, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1064, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(36, (1 : Int)), (1068, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(3, (1 : Int)), (1069, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(16, (1 : Int)), (1070, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(14, (1 : Int)), (1078, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part14_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part14 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [2408, 2422, 2438, 2446, 2457, 2474, 2500, 2534, 2536, 2545, 2546, 2550] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part14_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part14, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part14_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
set_option maxRecDepth 65536 in
def erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part15 : List Erdos1011Row := [⟨[(68, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(15, (1 : Int)), (1094, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(35, (1 : Int)), (1100, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(329, (2 : Int)), (457, (2 : Int)), (486, (2 : Int)), (492, (2 : Int)), (500, (2 : Int)), (521, (2 : Int)), (553, (2 : Int)), (581, (2 : Int)), (584, (2 : Int)), (585, (4 : Int)), (713, (2 : Int)), (742, (2 : Int)), (748, (2 : Int)), (756, (2 : Int)), (777, (2 : Int)), (809, (2 : Int)), (837, (2 : Int)), (840, (2 : Int)), (841, (4 : Int)), (870, (2 : Int)), (876, (2 : Int)), (884, (2 : Int)), (905, (2 : Int)), (937, (2 : Int)), (965, (2 : Int)), (968, (2 : Int)), (969, (4 : Int)), (998, (4 : Int)), (1001, (2 : Int)), (1004, (4 : Int)), (1006, (2 : Int)), (1012, (4 : Int)), (1014, (2 : Int)), (1029, (2 : Int)), (1032, (2 : Int)), (1033, (4 : Int)), (1061, (2 : Int)), (1064, (2 : Int)), (1065, (4 : Int)), (1092, (2 : Int)), (1093, (4 : Int)), (1096, (4 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (42 : Int)⟩,
    ⟨[(329, (1 : Int)), (457, (1 : Int)), (486, (2 : Int)), (492, (2 : Int)), (500, (2 : Int)), (521, (1 : Int)), (553, (1 : Int)), (581, (1 : Int)), (584, (1 : Int)), (585, (3 : Int)), (713, (1 : Int)), (742, (2 : Int)), (748, (2 : Int)), (756, (2 : Int)), (777, (1 : Int)), (809, (1 : Int)), (837, (1 : Int)), (840, (1 : Int)), (841, (3 : Int)), (870, (2 : Int)), (876, (2 : Int)), (884, (2 : Int)), (905, (1 : Int)), (937, (1 : Int)), (965, (1 : Int)), (968, (1 : Int)), (969, (3 : Int)), (998, (4 : Int)), (1001, (1 : Int)), (1004, (4 : Int)), (1006, (2 : Int)), (1012, (4 : Int)), (1014, (2 : Int)), (1029, (1 : Int)), (1032, (1 : Int)), (1033, (3 : Int)), (1061, (1 : Int)), (1064, (1 : Int)), (1065, (3 : Int)), (1092, (1 : Int)), (1093, (3 : Int)), (1096, (3 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (18 : Int)⟩,
    ⟨[(329, (2 : Int)), (457, (2 : Int)), (486, (1 : Int)), (492, (1 : Int)), (500, (1 : Int)), (521, (2 : Int)), (553, (2 : Int)), (581, (2 : Int)), (584, (2 : Int)), (585, (4 : Int)), (713, (2 : Int)), (742, (1 : Int)), (748, (1 : Int)), (756, (1 : Int)), (777, (2 : Int)), (809, (2 : Int)), (837, (2 : Int)), (840, (2 : Int)), (841, (4 : Int)), (870, (1 : Int)), (876, (1 : Int)), (884, (1 : Int)), (905, (2 : Int)), (937, (2 : Int)), (965, (2 : Int)), (968, (2 : Int)), (969, (4 : Int)), (998, (3 : Int)), (1001, (2 : Int)), (1004, (3 : Int)), (1012, (3 : Int)), (1029, (2 : Int)), (1032, (2 : Int)), (1033, (4 : Int)), (1061, (2 : Int)), (1064, (2 : Int)), (1065, (4 : Int)), (1092, (2 : Int)), (1093, (4 : Int)), (1096, (4 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (38 : Int)⟩,
    ⟨[(486, (1 : Int)), (492, (1 : Int)), (500, (1 : Int)), (585, (2 : Int)), (742, (1 : Int)), (748, (1 : Int)), (756, (1 : Int)), (841, (2 : Int)), (870, (1 : Int)), (876, (1 : Int)), (884, (1 : Int)), (969, (2 : Int)), (998, (3 : Int)), (1004, (3 : Int)), (1012, (3 : Int)), (1033, (2 : Int)), (1065, (2 : Int)), (1093, (2 : Int)), (1096, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-10 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part15_eq : erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part15 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 5) [2553, 2559, 2579, 2591, 2714, 2715, 2735, 2737, 2854, 2855, 2856, 2857] := by
  decide +kernel
theorem erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part15_sub : ∀ r ∈ erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part15, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 := by
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part15_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part12_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part13_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part14_sub
#print axioms erdos1011LP_n41_s10a6l5star_R127J101t5_sparse41_part15_sub
end ProofLab.Erdos1011N41
