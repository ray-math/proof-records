import ProofLab.Erdos1011N41S8L5R125J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t2_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (4, true, 2), (6, true, 2), (7, true, 4), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (15, true, 2), (18, true, 18), (20, true, 2), (21, true, 6), (23, true, 2), (25, true, 6), (29, true, 2), (31, true, 2), (33, true, 2), (35, true, 2), (37, true, 2), (38, true, 1), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 4), (43, true, 2), (44, true, 2), (55, false, 2), (56, false, 18)])
    (bcert := [(108, false, 2), (110, false, 2), (116, false, 2), (118, false, 2), (236, false, 2), (244, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t2_sparse0)
    (cert := [(0, true, 14), (2, true, 2), (3, true, 12), (5, true, 2), (7, true, 62), (8, true, 2), (9, true, 8), (10, true, 32), (11, true, 2), (12, true, 4), (13, true, 4), (14, true, 6), (15, true, 52), (16, true, 30), (17, true, 6), (19, true, 22), (20, true, 4), (22, true, 6), (23, true, 4), (24, true, 2), (26, true, 4), (27, true, 2), (28, true, 8), (30, true, 2), (32, true, 2), (34, true, 8), (36, true, 10), (37, true, 2), (38, true, 1), (39, true, 16), (40, true, 22), (41, true, 8), (42, true, 66), (43, true, 46), (44, true, 2), (45, true, 22), (46, true, 2), (47, true, 8), (48, true, 6), (49, true, 8), (50, true, 8), (51, true, 8), (52, true, 6), (53, true, 6), (54, true, 8), (55, false, 52), (56, true, 22), (57, false, 36)])
    (bcert := [(108, false, 2), (116, false, 2), (1126, false, 14), (1134, false, 14), (1142, false, 14), (1158, false, 14), (1166, false, 8), (1174, false, 6), (1190, false, 14), (1198, false, 8), (1222, false, 8), (1230, false, 2), (1252, false, 14), (1253, false, 14), (1254, false, 6), (1256, false, 14), (1257, false, 6), (1260, false, 14), (1261, false, 8), (1262, false, 6), (1268, false, 14), (1270, false, 6), (1272, false, 8), (1284, false, 14), (1285, false, 8), (1286, false, 6), (1292, false, 8), (1293, false, 2), (1300, false, 6), (1316, false, 14), (1317, false, 14), (1318, false, 6), (1320, false, 6), (1321, false, 6), (1324, false, 8), (1325, false, 8), (1348, false, 8), (1349, false, 8), (1356, false, 2), (1357, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
