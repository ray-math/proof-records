import ProofLab.Erdos1011N41S8L5R111J37T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t2_sparse4)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (9, true, 22), (10, true, 12), (15, true, 12), (16, true, 2), (17, true, 46), (24, true, 22), (25, true, 12), (26, true, 22), (27, true, 12), (28, true, 52), (29, true, 10), (30, true, 10), (31, true, 2), (32, true, 22), (33, true, 22), (35, true, 22), (36, true, 12), (37, true, 44), (40, true, 2), (41, true, 2), (42, true, 8), (43, true, 26), (45, true, 24), (46, true, 12), (48, true, 12), (49, true, 1), (50, true, 10), (51, true, 22), (52, true, 22), (61, false, 46), (62, true, 22), (63, true, 22), (64, true, 60), (65, false, 46)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t2_sparse4)
    (cert := [(0, true, 4), (3, true, 5), (6, true, 3), (7, true, 2), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (17, true, 14), (18, true, 1), (19, true, 2), (20, true, 1), (21, true, 2), (22, true, 3), (23, true, 2), (24, true, 2), (25, true, 1), (26, true, 2), (27, true, 1), (28, true, 2), (29, true, 2), (30, true, 1), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 1), (38, true, 3), (39, true, 4), (42, true, 3), (44, true, 2), (46, true, 1), (47, true, 2), (48, true, 1), (50, true, 1), (51, true, 4), (52, true, 5), (53, true, 2), (54, true, 5), (55, true, 2), (56, true, 2), (57, true, 3), (58, true, 2), (59, true, 2), (60, true, 1), (61, false, 14), (62, true, 2), (63, true, 2), (64, true, 4), (65, true, 7)])
    (bcert := [(1140, false, 2), (1142, false, 2), (1144, false, 2), (1172, false, 2), (1176, false, 2), (1204, false, 2), (1206, false, 2), (1208, false, 2), (1236, false, 2), (1240, false, 2), (1252, false, 3), (1253, false, 3), (1254, false, 3), (1256, false, 3), (1257, false, 2), (1260, false, 3), (1261, false, 1), (1262, false, 3), (1284, false, 3), (1285, false, 2), (1286, false, 1), (1288, false, 3), (1289, false, 2), (1292, false, 1), (1294, false, 1), (1316, false, 3), (1317, false, 3), (1318, false, 3), (1320, false, 3), (1321, false, 2), (1324, false, 3), (1325, false, 1), (1326, false, 3), (1348, false, 3), (1349, false, 2), (1350, false, 1), (1352, false, 3), (1353, false, 2), (1356, false, 1), (1358, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
