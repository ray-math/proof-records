import ProofLab.Erdos1011N41S8L5R125J37T2Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse10)
    (cert := [(0, true, 4), (1, true, 3), (9, true, 12), (12, true, 4), (13, true, 1), (14, true, 4), (23, true, 1), (25, true, 1), (27, true, 3), (28, true, 4), (29, true, 4), (30, true, 3), (31, true, 3), (35, true, 3), (37, true, 4), (38, true, 4), (40, true, 6), (41, true, 1), (42, true, 2), (45, true, 3), (46, true, 3), (47, true, 2), (48, true, 3), (50, true, 1), (51, false, 12), (52, true, 17), (53, false, 4)])
    (bcert := [(1126, false, 3), (1134, false, 3), (1142, false, 3), (1158, false, 3), (1166, false, 2), (1190, false, 3), (1198, false, 3), (1206, false, 3), (1222, false, 2), (1230, false, 2), (1252, false, 4), (1253, false, 4), (1254, false, 1), (1256, false, 4), (1257, false, 4), (1260, false, 4), (1261, false, 3), (1262, false, 1), (1268, false, 4), (1270, false, 1), (1272, false, 1), (1284, false, 4), (1285, false, 4), (1286, false, 1), (1288, false, 4), (1289, false, 4), (1292, false, 3), (1293, false, 3), (1300, false, 1), (1304, false, 1), (1316, false, 4), (1317, false, 3), (1318, false, 1), (1320, false, 3), (1321, false, 3), (1324, false, 4), (1325, false, 3), (1326, false, 1), (1332, false, 4), (1334, false, 1), (1348, false, 3), (1349, false, 3), (1352, false, 3), (1353, false, 3), (1356, false, 3), (1357, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse10)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 6), (9, true, 18), (10, true, 4), (11, true, 4), (15, true, 8), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 4), (24, true, 2), (25, true, 2), (26, true, 2), (28, true, 4), (29, true, 2), (30, true, 6), (31, true, 2), (32, true, 4), (33, true, 2), (34, true, 4), (35, true, 4), (36, true, 1), (37, true, 6), (38, true, 4), (39, true, 2), (40, true, 8), (42, true, 4), (43, true, 4), (44, true, 4), (45, true, 4), (46, true, 4), (47, true, 4), (49, true, 4), (51, false, 18), (52, true, 14), (53, true, 8), (54, false, 8)])
    (bcert := [(1126, false, 4), (1134, false, 4), (1142, false, 4), (1158, false, 4), (1166, false, 4), (1190, false, 4), (1198, false, 4), (1206, false, 4), (1252, false, 4), (1253, false, 4), (1256, false, 4), (1257, false, 4), (1260, false, 4), (1261, false, 4), (1268, false, 4), (1284, false, 4), (1285, false, 4), (1288, false, 4), (1289, false, 4), (1292, false, 4), (1293, false, 4), (1316, false, 4), (1324, false, 4), (1332, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
