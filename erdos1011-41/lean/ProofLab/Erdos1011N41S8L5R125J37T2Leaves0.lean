import ProofLab.Erdos1011N41S8L5R125J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse0)
    (cert := [(0, true, 14), (2, true, 23), (4, true, 7), (5, true, 7), (6, true, 7), (7, true, 7), (8, true, 16), (9, true, 25), (10, true, 7), (11, true, 7), (12, true, 7), (13, true, 14), (14, true, 7), (15, true, 7), (16, true, 39), (17, true, 7), (18, true, 7), (19, true, 7), (22, true, 7), (23, true, 7), (24, true, 7), (25, true, 5), (26, true, 16), (27, true, 7), (28, true, 2), (29, true, 10), (30, true, 9), (31, true, 207), (34, true, 14), (36, true, 21), (38, true, 14), (40, true, 28), (42, true, 7), (44, true, 14), (46, true, 14), (48, true, 7), (49, true, 7), (50, true, 18), (51, true, 3), (53, true, 7), (55, true, 16), (56, true, 2), (58, true, 7), (60, true, 14), (62, true, 7), (64, true, 21), (65, true, 7), (66, true, 7), (67, true, 7), (68, true, 14), (69, true, 7), (70, true, 14), (71, true, 7), (72, true, 7), (73, true, 7), (74, true, 7), (75, true, 7), (76, true, 7), (77, true, 7), (78, true, 7), (79, true, 7), (80, false, 39), (81, false, 30), (82, false, 16), (83, false, 207)])
    (bcert := [(1126, false, 7), (1134, false, 7), (1142, false, 7), (1158, false, 7), (1166, false, 7), (1190, false, 7), (1198, false, 7), (1206, false, 7), (1252, false, 7), (1253, false, 7), (1256, false, 7), (1257, false, 7), (1260, false, 7), (1268, false, 7), (1272, false, 7), (1284, false, 7), (1285, false, 7), (1288, false, 7), (1289, false, 7), (1300, false, 7), (1304, false, 7), (1316, false, 7), (1317, false, 7), (1320, false, 7), (1321, false, 7), (1324, false, 7), (1332, false, 7), (1336, false, 7), (1348, false, 7), (1349, false, 7), (1352, false, 7), (1353, false, 7), (1364, false, 7), (1368, false, 7)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse0)
    (cert := [(1, true, 6), (2, true, 1), (3, true, 3), (8, true, 2), (10, true, 2), (11, true, 1), (12, true, 1), (14, true, 1), (16, true, 9), (17, true, 1), (20, true, 17), (21, true, 3), (22, true, 2), (24, true, 1), (25, true, 2), (26, true, 1), (27, true, 1), (28, true, 1), (29, true, 1), (30, true, 1), (32, true, 5), (33, true, 2), (35, true, 5), (37, true, 2), (39, true, 4), (41, true, 1), (43, true, 1), (45, true, 1), (47, true, 1), (49, true, 1), (52, true, 3), (54, true, 1), (55, true, 2), (56, true, 2), (57, true, 1), (59, true, 1), (61, true, 1), (63, true, 3), (67, true, 1), (80, false, 9), (81, false, 4), (82, false, 4), (83, true, 5), (84, false, 17), (85, false, 3), (86, false, 7)])
    (bcert := [(137, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
