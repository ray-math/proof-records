import ProofLab.Erdos1011N41S8L5R125J37T2Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse8)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 2), (3, true, 2), (11, true, 2), (14, true, 5), (18, true, 1), (19, true, 1), (28, true, 1), (31, true, 1), (32, true, 1), (33, true, 1), (34, true, 2), (35, true, 2), (36, true, 1), (37, true, 1), (38, true, 1), (40, true, 1), (42, true, 1), (44, true, 1), (45, true, 1), (47, true, 2), (50, true, 1), (51, true, 1), (52, true, 1), (53, true, 1), (54, true, 1), (55, true, 1), (57, true, 1), (58, false, 5), (59, false, 1), (60, true, 8), (61, false, 3)])
    (bcert := [(1126, false, 1), (1134, false, 1), (1142, false, 1), (1158, false, 1), (1174, false, 1), (1190, false, 1), (1198, false, 1), (1206, false, 1), (1252, false, 1), (1253, false, 1), (1256, false, 1), (1257, false, 1), (1260, false, 1), (1268, false, 1), (1272, false, 1), (1284, false, 1), (1285, false, 1), (1288, false, 1), (1289, false, 1), (1300, false, 1), (1304, false, 1), (1316, false, 1), (1324, false, 1), (1332, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse8)
    (cert := [(0, true, 10), (1, true, 4), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 4), (12, true, 2), (13, true, 10), (14, true, 16), (15, true, 8), (16, true, 8), (17, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 26), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 4), (29, true, 8), (30, true, 2), (31, true, 2), (32, true, 8), (33, true, 12), (34, true, 10), (36, true, 10), (37, true, 12), (39, true, 2), (41, true, 8), (43, true, 1), (44, true, 8), (45, true, 10), (46, true, 2), (47, true, 14), (48, true, 2), (49, true, 2), (50, true, 8), (52, true, 8), (54, true, 8), (55, true, 6), (56, true, 8), (58, false, 16), (59, false, 2), (60, true, 52), (61, true, 12), (62, false, 26)])
    (bcert := [(1126, false, 6), (1134, false, 6), (1142, false, 6), (1158, false, 6), (1174, false, 6), (1190, false, 6), (1198, false, 6), (1206, false, 6), (1222, false, 6), (1238, false, 6), (1252, false, 8), (1253, false, 8), (1256, false, 8), (1257, false, 8), (1260, false, 8), (1268, false, 8), (1272, false, 8), (1284, false, 8), (1285, false, 8), (1288, false, 8), (1289, false, 8), (1300, false, 8), (1304, false, 8), (1316, false, 8), (1317, false, 8), (1320, false, 8), (1321, false, 8), (1324, false, 8), (1332, false, 8), (1336, false, 8), (1348, false, 8), (1349, false, 8), (1352, false, 8), (1353, false, 8), (1364, false, 8), (1368, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
