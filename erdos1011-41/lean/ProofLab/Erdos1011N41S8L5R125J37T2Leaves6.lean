import ProofLab.Erdos1011N41S8L5R125J37T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse6)
    (cert := [(0, true, 60), (1, true, 12), (2, true, 16), (3, true, 14), (5, true, 28), (8, true, 26), (9, true, 22), (10, true, 22), (11, true, 10), (12, true, 22), (13, true, 18), (14, true, 18), (15, true, 26), (16, true, 8), (17, true, 174), (18, true, 8), (19, true, 8), (20, true, 8), (21, true, 2), (22, true, 10), (23, true, 26), (24, true, 34), (25, true, 26), (26, true, 22), (27, true, 42), (28, true, 6), (29, true, 54), (30, true, 30), (31, true, 12), (32, true, 6), (33, true, 26), (34, true, 26), (35, true, 36), (36, true, 34), (37, true, 68), (41, true, 48), (43, true, 18), (44, true, 28), (45, true, 22), (46, true, 28), (48, true, 28), (49, true, 9), (50, true, 4), (51, true, 52), (52, true, 54), (53, true, 26), (54, true, 64), (55, true, 26), (56, true, 2), (57, true, 28), (58, true, 28), (59, true, 28), (60, true, 36), (61, true, 28), (62, true, 8), (63, true, 26), (64, true, 2), (65, false, 174), (66, false, 44), (67, false, 46), (69, true, 26), (70, true, 32), (71, true, 70), (72, false, 18), (73, false, 90)])
    (bcert := [(1126, false, 28), (1134, false, 28), (1142, false, 28), (1158, false, 28), (1166, false, 2), (1174, false, 28), (1190, false, 28), (1198, false, 28), (1206, false, 26), (1252, false, 36), (1253, false, 36), (1256, false, 36), (1257, false, 34), (1260, false, 36), (1261, false, 2), (1268, false, 36), (1272, false, 36), (1284, false, 36), (1285, false, 34), (1288, false, 36), (1289, false, 34), (1292, false, 10), (1300, false, 36), (1304, false, 36), (1316, false, 36), (1317, false, 2), (1324, false, 36), (1325, false, 2), (1332, false, 34), (1348, false, 8), (1356, false, 8), (1364, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse6)
    (cert := [(0, true, 14), (1, true, 4), (2, true, 2), (3, true, 7), (4, true, 2), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 3), (10, true, 3), (11, true, 4), (12, true, 3), (17, true, 45), (18, true, 4), (19, true, 4), (20, true, 4), (22, true, 4), (23, true, 4), (24, true, 8), (25, true, 6), (26, true, 3), (28, true, 9), (29, true, 14), (30, true, 7), (31, true, 2), (33, true, 6), (34, true, 4), (35, true, 10), (36, true, 10), (38, true, 12), (39, true, 1), (40, true, 8), (42, true, 6), (44, true, 4), (45, true, 3), (46, true, 4), (47, true, 4), (50, true, 3), (51, true, 10), (52, true, 10), (53, true, 6), (54, true, 12), (55, true, 4), (57, true, 4), (58, true, 4), (59, true, 4), (60, true, 8), (61, true, 4), (62, true, 4), (63, true, 4), (65, false, 45), (66, false, 6), (67, false, 6), (69, true, 6), (70, true, 11), (71, true, 20), (72, false, 6), (73, true, 9), (74, false, 8)])
    (bcert := [(1126, false, 4), (1134, false, 4), (1142, false, 4), (1158, false, 4), (1174, false, 4), (1190, false, 4), (1198, false, 4), (1206, false, 4), (1252, false, 8), (1253, false, 8), (1256, false, 8), (1257, false, 8), (1260, false, 8), (1268, false, 8), (1272, false, 8), (1284, false, 8), (1285, false, 8), (1288, false, 8), (1289, false, 8), (1292, false, 4), (1300, false, 8), (1304, false, 8), (1316, false, 8), (1324, false, 8), (1332, false, 8), (1348, false, 4), (1356, false, 4), (1364, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
