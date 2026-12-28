import ProofLab.Erdos1011N41S8L5R63J37T2Sparse29

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf58 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse29)
    (cert := [(1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (6, true, 1), (10, true, 1), (11, true, 3), (12, true, 2), (17, true, 11), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 2), (25, true, 1), (26, true, 1), (27, true, 1), (30, true, 1), (31, true, 1), (32, true, 1), (35, true, 1), (37, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (52, true, 1), (55, true, 1), (56, true, 3), (57, false, 11), (58, true, 4), (59, true, 1), (60, false, 2)])
    (bcert := [(1188, false, 1), (1189, false, 1), (1190, false, 1), (1192, false, 1), (1193, false, 1), (1196, false, 1), (1198, false, 1), (1204, false, 1), (1206, false, 1), (1208, false, 1), (1220, false, 1), (1221, false, 1), (1222, false, 1), (1224, false, 1), (1225, false, 1), (1228, false, 1), (1230, false, 1), (1236, false, 1), (1238, false, 1), (1240, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse29_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf59 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse29)
    (cert := [(0, true, 2), (1, true, 4), (2, true, 5), (3, true, 3), (5, true, 3), (7, true, 2), (8, true, 2), (9, true, 6), (10, true, 4), (13, true, 5), (14, true, 5), (15, true, 9), (16, true, 5), (17, true, 23), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 2), (22, true, 2), (23, true, 2), (25, true, 4), (26, true, 3), (27, true, 4), (28, true, 1), (29, true, 1), (30, true, 2), (31, true, 2), (32, true, 3), (33, true, 1), (34, true, 7), (35, true, 5), (36, true, 1), (37, true, 3), (38, true, 1), (39, true, 1), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 2), (47, true, 1), (48, true, 1), (49, true, 2), (50, true, 1), (51, true, 1), (52, true, 1), (53, true, 1), (54, true, 1), (55, true, 2), (56, true, 4), (57, false, 23), (58, true, 10), (59, true, 6), (60, true, 19), (61, false, 7)])
    (bcert := [(1188, false, 2), (1189, false, 2), (1190, false, 2), (1192, false, 2), (1193, false, 2), (1196, false, 2), (1198, false, 2), (1204, false, 2), (1206, false, 1), (1208, false, 2), (1220, false, 2), (1221, false, 2), (1222, false, 1), (1224, false, 2), (1225, false, 2), (1228, false, 1), (1230, false, 1), (1236, false, 2), (1240, false, 2), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1261, false, 1), (1262, false, 2), (1268, false, 2), (1270, false, 2), (1272, false, 1), (1284, false, 2), (1286, false, 1), (1288, false, 2), (1292, false, 1), (1294, false, 1), (1300, false, 1), (1304, false, 1), (1316, false, 1), (1318, false, 1), (1320, false, 1), (1324, false, 1), (1326, false, 1), (1348, false, 1), (1352, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse29_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
