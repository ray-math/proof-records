import ProofLab.Erdos1011N41S8L5R127J37T2Sparse23

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf46 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse23)
    (cert := [(0, true, 26), (1, true, 42), (2, true, 98), (3, true, 124), (4, true, 98), (5, true, 98), (7, true, 26), (11, true, 82), (12, true, 124), (14, true, 20), (15, true, 6), (16, true, 98), (20, true, 98), (22, true, 26), (23, true, 26), (25, true, 26), (27, true, 124), (28, true, 242), (29, true, 124), (30, true, 84), (32, true, 14), (33, true, 242), (34, true, 144), (36, true, 26), (37, true, 98), (39, true, 26), (42, true, 56), (44, true, 14), (46, true, 14), (48, true, 14), (49, true, 40), (50, true, 40), (52, true, 26), (55, true, 56), (57, true, 26), (58, true, 26), (60, true, 26), (62, true, 7), (63, true, 42), (64, true, 124), (65, true, 124), (66, true, 98), (67, true, 26), (92, true, 206), (93, true, 98), (94, true, 124), (95, true, 124), (97, true, 98), (98, true, 186), (99, true, 26), (100, true, 186), (101, true, 28), (102, false, 184)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse23_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf47 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse23)
    (cert := [(0, true, 810), (2, true, 438), (3, true, 802), (5, true, 628), (6, true, 102), (8, true, 212), (9, true, 382), (10, true, 38), (11, true, 3574), (12, true, 1286), (13, true, 2772), (15, true, 658), (16, true, 972), (17, true, 102), (18, true, 38), (19, true, 38), (20, true, 972), (21, true, 102), (22, true, 314), (24, true, 314), (26, true, 696), (27, true, 900), (28, true, 764), (29, true, 938), (30, true, 630), (31, true, 38), (32, true, 134), (33, true, 802), (35, true, 3846), (36, true, 450), (37, true, 590), (38, true, 38), (40, true, 72), (41, true, 208), (42, true, 362), (43, true, 38), (44, true, 134), (45, true, 38), (46, true, 134), (47, true, 38), (48, true, 134), (49, true, 270), (51, true, 270), (52, true, 484), (53, true, 38), (54, true, 38), (55, true, 400), (56, true, 38), (57, true, 174), (59, true, 174), (60, true, 30), (61, true, 492), (62, true, 67), (63, true, 228), (64, true, 904), (65, true, 866), (66, true, 590), (68, true, 174), (69, true, 38), (70, true, 38), (71, true, 72), (72, true, 208), (73, true, 38), (74, true, 38), (75, true, 38), (76, true, 136), (77, true, 136), (78, true, 484), (79, true, 38), (80, true, 38), (81, true, 38), (82, true, 38), (83, true, 174), (84, true, 174), (85, true, 522), (86, true, 174), (87, true, 102), (88, true, 34), (89, true, 174), (90, true, 174), (91, true, 38), (92, true, 4860), (93, true, 972), (94, true, 900), (95, true, 938), (96, false, 2772), (97, true, 972), (98, true, 440), (99, true, 450), (100, true, 402), (101, true, 268), (102, true, 3712)])
    (bcert := [(1252, false, 174), (1253, false, 174), (1254, false, 174), (1256, false, 174), (1257, false, 174), (1260, false, 174), (1262, false, 38), (1268, false, 174), (1284, false, 174), (1286, false, 102), (1292, false, 136), (1300, false, 140), (1316, false, 174), (1318, false, 38), (1324, false, 174), (1326, false, 38), (1348, false, 136), (1356, false, 136)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse23_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
