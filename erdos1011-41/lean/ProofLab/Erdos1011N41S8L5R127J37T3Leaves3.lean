import ProofLab.Erdos1011N41S8L5R127J37T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t3_sparse3)
    (cert := [(0, true, 135), (1, true, 48), (2, true, 66), (3, true, 89), (4, true, 71), (5, true, 107), (6, true, 90), (7, true, 152), (8, true, 17), (10, true, 17), (11, true, 15), (12, true, 30), (13, true, 17), (14, true, 457), (15, true, 45), (16, true, 17), (17, true, 15), (18, true, 17), (19, true, 17), (20, true, 15), (21, true, 45), (22, true, 45), (23, true, 45), (24, true, 120), (25, true, 57), (27, true, 47), (29, true, 57), (30, true, 2), (31, true, 24), (32, true, 57), (33, true, 105), (34, true, 48), (35, true, 50), (36, true, 137), (38, true, 90), (39, true, 2), (40, true, 15), (41, true, 57), (42, true, 2), (43, true, 24), (44, true, 2), (45, true, 24), (46, true, 2), (47, true, 24), (48, true, 39), (49, true, 39), (50, true, 30), (51, true, 2), (52, true, 20), (54, true, 39), (55, true, 2), (56, true, 30), (57, true, 30), (58, true, 30), (59, true, 12), (61, true, 33), (62, true, 135), (63, true, 152), (64, true, 90), (65, true, 2), (66, true, 15), (67, true, 15), (68, true, 15), (69, true, 15), (70, true, 30), (71, true, 30), (72, true, 30), (73, true, 30), (74, true, 15), (75, true, 15), (76, true, 15), (77, true, 15), (78, true, 120), (80, false, 457), (81, true, 47), (82, true, 179), (83, true, 137)])
    (bcert := [(1252, false, 15), (1253, false, 15), (1254, false, 15), (1256, false, 15), (1257, false, 15), (1260, false, 15), (1268, false, 15), (1284, false, 15), (1285, false, 15), (1286, false, 15), (1288, false, 15), (1289, false, 15), (1292, false, 15), (1316, false, 15), (1320, false, 15), (1324, false, 15), (1348, false, 15), (1352, false, 15), (1356, false, 15)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t3_sparse3)
    (cert := [(9, true, 2), (26, true, 7), (28, true, 1), (37, true, 1), (38, true, 3), (53, true, 2), (60, true, 1), (81, false, 7)])
    (bcert := [(137, false, 1), (230, false, 1), (236, false, 1), (244, false, 1), (261, false, 1), (292, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
