import ProofLab.Erdos1011PricingLPSparse
set_option maxRecDepth 65536 in
def erdos1011LP_s10a6l5star_R127J101t2_sparse87_chunk1 : List Erdos1011Row :=
  [⟨[(48, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(29, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(8, (1 : Int)), (1065, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(57, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(58, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(59, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(67, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(68, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(69, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(78, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(79, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(89, (1 : Int)), (1092, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(7, (1 : Int)), (1093, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(27, (1 : Int)), (1096, (-1 : Int))], none, some (0 : Int)⟩,
    ⟨[(486, (2 : Int)), (492, (2 : Int)), (500, (2 : Int)), (585, (2 : Int)), (742, (2 : Int)), (748, (2 : Int)), (756, (2 : Int)), (841, (2 : Int)), (870, (2 : Int)), (876, (2 : Int)), (884, (2 : Int)), (969, (2 : Int)), (998, (4 : Int)), (1004, (4 : Int)), (1006, (2 : Int)), (1012, (4 : Int)), (1014, (2 : Int)), (1033, (2 : Int)), (1065, (2 : Int)), (1093, (2 : Int)), (1096, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-4 : Int)⟩,
    ⟨[(486, (1 : Int)), (492, (1 : Int)), (500, (1 : Int)), (585, (2 : Int)), (742, (1 : Int)), (748, (1 : Int)), (756, (1 : Int)), (841, (2 : Int)), (870, (1 : Int)), (876, (1 : Int)), (884, (1 : Int)), (969, (2 : Int)), (998, (3 : Int)), (1004, (3 : Int)), (1012, (3 : Int)), (1033, (2 : Int)), (1065, (2 : Int)), (1093, (2 : Int)), (1096, (2 : Int)), (2, (-2 : Int)), (3, (-2 : Int)), (4, (-2 : Int)), (5, (-2 : Int)), (6, (-2 : Int)), (7, (-2 : Int)), (8, (-2 : Int)), (9, (-2 : Int)), (13, (-2 : Int)), (14, (-2 : Int)), (15, (-2 : Int)), (16, (-2 : Int)), (17, (-2 : Int)), (18, (-2 : Int)), (19, (-2 : Int)), (24, (-2 : Int)), (25, (-2 : Int)), (26, (-2 : Int)), (27, (-2 : Int)), (28, (-2 : Int)), (29, (-2 : Int)), (35, (-2 : Int)), (36, (-2 : Int)), (37, (-2 : Int)), (38, (-2 : Int)), (39, (-2 : Int)), (45, (-2 : Int)), (46, (-2 : Int)), (47, (-2 : Int)), (48, (-2 : Int)), (49, (-2 : Int)), (56, (-2 : Int)), (57, (-2 : Int)), (58, (-2 : Int)), (59, (-2 : Int)), (67, (-2 : Int)), (68, (-2 : Int)), (69, (-2 : Int)), (78, (-2 : Int)), (79, (-2 : Int)), (89, (-2 : Int))], none, some (-8 : Int)⟩,
    ⟨[(5, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(6, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(25, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(26, (1 : Int))], none, some (0 : Int)⟩,
    ⟨[(56, (1 : Int))], none, some (0 : Int)⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem erdos1011LP_s10a6l5star_R127J101t2_sparse87_chunk1_eq : erdos1011LP_s10a6l5star_R127J101t2_sparse87_chunk1 = erdos1011LPSelectRows (erdos1011LPRows 10 5 6 73 19 2 127 101 2) [2231, 2296, 2433, 2533, 2534, 2535, 2536, 2537, 2538, 2539, 2540, 2541, 2545, 2577, 2716, 2737, 2854, 2855, 2856, 2857, 2858] := by
  decide +kernel

theorem erdos1011LP_s10a6l5star_R127J101t2_sparse87_chunk1_subset (r : Erdos1011Row) (hr : r ∈ erdos1011LP_s10a6l5star_R127J101t2_sparse87_chunk1) :
    r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 := by
  rw [erdos1011LP_s10a6l5star_R127J101t2_sparse87_chunk1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr
