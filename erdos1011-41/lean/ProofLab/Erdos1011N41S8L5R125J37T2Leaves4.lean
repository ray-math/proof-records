import ProofLab.Erdos1011N41S8L5R125J37T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse4)
    (cert := [(0, true, 15), (1, true, 8), (2, true, 6), (4, true, 8), (5, true, 8), (6, true, 1), (7, true, 1), (8, true, 7), (9, true, 4), (10, true, 4), (12, true, 4), (15, true, 34), (16, true, 7), (17, true, 7), (18, true, 4), (19, true, 8), (21, true, 4), (22, true, 6), (23, true, 6), (24, true, 4), (25, true, 11), (26, true, 11), (27, true, 11), (28, true, 8), (30, true, 8), (32, true, 8), (33, true, 7), (34, true, 4), (35, true, 6), (36, true, 6), (37, true, 2), (39, true, 7), (40, true, 4), (42, true, 7), (43, true, 7), (45, true, 4), (46, true, 15), (47, true, 15), (48, true, 8), (49, true, 14), (50, true, 7), (51, true, 7), (52, true, 7), (53, true, 7), (54, true, 7), (55, true, 7), (56, true, 7), (57, false, 34), (58, false, 10), (59, false, 8), (60, true, 8), (61, false, 4), (62, true, 8), (64, false, 7), (65, true, 21), (66, true, 8)])
    (bcert := [(1126, false, 7), (1134, false, 7), (1142, false, 7), (1158, false, 7), (1174, false, 7), (1190, false, 7), (1198, false, 7), (1206, false, 7), (1252, false, 7), (1253, false, 7), (1256, false, 7), (1257, false, 7), (1260, false, 7), (1268, false, 7), (1272, false, 7), (1284, false, 7), (1285, false, 7), (1288, false, 7), (1289, false, 7), (1300, false, 7), (1304, false, 7), (1316, false, 7), (1324, false, 7), (1332, false, 7)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse4)
    (cert := [(0, true, 1), (1, true, 2), (2, true, 1), (3, true, 1), (4, true, 2), (6, true, 2), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 2), (14, true, 3), (18, true, 4), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 2), (23, true, 1), (24, true, 3), (25, true, 2), (26, true, 1), (28, true, 2), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 3), (34, true, 1), (35, true, 1), (36, true, 2), (38, true, 1), (40, true, 1), (41, true, 1), (44, true, 1), (46, true, 2), (47, true, 2), (48, true, 2), (58, false, 2), (59, false, 3), (60, true, 2), (61, false, 4), (62, true, 1), (63, true, 2), (64, true, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
