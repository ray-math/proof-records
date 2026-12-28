import ProofLab.Erdos1011N41S8L5R125J101T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t2_sparse2)
    (cert := [(0, true, 10), (1, true, 2), (2, true, 8), (4, true, 10), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 12), (14, true, 2), (16, true, 4), (17, true, 2), (18, true, 8), (19, true, 18), (20, true, 8), (21, true, 2), (24, true, 2), (27, true, 2), (29, true, 2), (32, true, 2), (33, true, 4), (36, true, 2), (37, true, 2), (38, true, 2), (41, true, 2), (42, true, 1), (43, true, 18), (44, true, 18), (45, true, 8), (46, true, 10), (47, true, 18), (48, true, 2), (49, true, 8), (55, true, 8), (56, true, 8), (57, true, 2), (58, false, 12), (59, true, 30)])
    (bcert := [(1126, false, 8), (1134, false, 8), (1142, false, 8), (1158, false, 8), (1190, false, 8), (1222, false, 8), (1252, false, 8), (1253, false, 8), (1254, false, 8), (1256, false, 8), (1260, false, 8), (1262, false, 8), (1268, false, 8), (1270, false, 8), (1272, false, 8), (1284, false, 8), (1285, false, 8), (1286, false, 8), (1316, false, 8), (1317, false, 8), (1318, false, 8), (1348, false, 8), (1349, false, 8), (1350, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t2_sparse2)
    (cert := [(0, true, 12), (2, true, 8), (3, true, 8), (4, true, 14), (5, true, 8), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 6), (12, true, 6), (13, true, 46), (14, true, 6), (15, true, 12), (17, true, 6), (18, true, 6), (20, true, 6), (22, true, 6), (23, true, 2), (25, true, 6), (26, true, 2), (28, true, 6), (29, true, 2), (30, true, 4), (31, true, 6), (34, true, 12), (35, true, 6), (37, true, 6), (38, true, 6), (39, true, 2), (40, true, 6), (42, true, 3), (43, true, 20), (44, true, 20), (45, true, 6), (46, true, 12), (47, true, 20), (48, true, 6), (49, true, 10), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 6), (56, true, 8), (57, true, 6), (58, true, 6), (59, false, 46)])
    (bcert := [(1126, false, 8), (1134, false, 8), (1142, false, 8), (1158, false, 8), (1166, false, 2), (1190, false, 8), (1198, false, 2), (1222, false, 8), (1230, false, 2), (1252, false, 8), (1253, false, 8), (1254, false, 6), (1256, false, 8), (1260, false, 8), (1261, false, 2), (1262, false, 6), (1268, false, 8), (1270, false, 6), (1272, false, 8), (1284, false, 8), (1285, false, 8), (1286, false, 6), (1292, false, 2), (1293, false, 2), (1316, false, 8), (1317, false, 8), (1318, false, 6), (1324, false, 2), (1325, false, 2), (1348, false, 8), (1349, false, 8), (1350, false, 6), (1356, false, 2), (1357, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
