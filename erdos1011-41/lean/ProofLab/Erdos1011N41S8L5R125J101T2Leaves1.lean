import ProofLab.Erdos1011N41S8L5R125J101T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t2_sparse1)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 2), (3, true, 27), (4, true, 2), (7, true, 4), (8, true, 4), (10, true, 1), (12, true, 15), (16, true, 3), (17, true, 3), (19, true, 1), (21, true, 18), (22, true, 4), (25, true, 6), (26, true, 4), (28, true, 2), (29, true, 4), (31, true, 2), (32, true, 1), (33, true, 2), (35, true, 5), (41, true, 2), (42, true, 2), (46, true, 2), (49, true, 7), (52, true, 2), (54, true, 1), (56, true, 17), (57, true, 17), (58, true, 7), (59, true, 22), (60, true, 18), (61, true, 2), (62, true, 16), (63, true, 5), (64, true, 5), (65, true, 5), (66, true, 6), (67, true, 5), (69, true, 5), (70, true, 1), (71, true, 10), (72, false, 16), (73, true, 18), (74, true, 6)])
    (bcert := [(108, false, 2), (116, false, 2), (1126, false, 10), (1134, false, 10), (1142, false, 10), (1158, false, 10), (1166, false, 5), (1190, false, 10), (1198, false, 5), (1222, false, 10), (1230, false, 5), (1252, false, 11), (1253, false, 11), (1254, false, 5), (1256, false, 11), (1257, false, 1), (1260, false, 11), (1261, false, 5), (1262, false, 5), (1268, false, 11), (1270, false, 5), (1272, false, 11), (1284, false, 11), (1285, false, 10), (1286, false, 5), (1292, false, 6), (1293, false, 5), (1300, false, 1), (1316, false, 11), (1317, false, 10), (1318, false, 5), (1324, false, 6), (1325, false, 5), (1332, false, 1), (1348, false, 11), (1349, false, 10), (1350, false, 5), (1356, false, 6), (1357, false, 5), (1364, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t2_sparse1)
    (cert := [(0, true, 32), (3, true, 30), (5, true, 30), (6, true, 8), (7, true, 38), (8, true, 38), (9, true, 10), (11, true, 10), (13, true, 40), (14, true, 8), (15, true, 30), (18, true, 10), (20, true, 198), (22, true, 38), (23, true, 2), (24, true, 48), (25, true, 2), (26, true, 38), (27, true, 8), (30, true, 38), (34, true, 38), (36, true, 38), (37, true, 22), (38, true, 16), (39, true, 24), (40, true, 14), (41, true, 76), (43, true, 38), (44, true, 8), (45, true, 30), (47, true, 30), (48, true, 8), (50, true, 6), (51, true, 2), (53, true, 30), (55, true, 19), (56, true, 30), (57, true, 30), (59, true, 30), (60, true, 40), (61, true, 30), (62, true, 10), (66, true, 10), (68, true, 10), (72, true, 40), (73, false, 198), (74, false, 84)])
    (bcert := [(238, false, 24), (1252, false, 10), (1253, false, 10), (1256, false, 10), (1257, false, 10), (1260, false, 10), (1261, false, 10), (1268, false, 10), (1284, false, 10), (1292, false, 10), (1300, false, 10), (1316, false, 10), (1324, false, 10), (1332, false, 10), (1348, false, 10), (1356, false, 10), (1364, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
