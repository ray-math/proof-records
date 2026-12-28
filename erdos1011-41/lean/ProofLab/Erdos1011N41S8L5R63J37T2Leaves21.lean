import ProofLab.Erdos1011N41S8L5R63J37T2Sparse21

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse21)
    (cert := [(0, true, 1), (1, true, 1), (3, true, 1), (4, true, 1), (6, true, 1), (7, true, 1), (9, true, 1), (11, true, 1), (12, true, 3), (13, true, 1), (14, true, 2), (17, true, 6), (18, true, 3), (19, true, 1), (21, true, 1), (22, true, 1), (23, true, 1), (25, true, 1), (26, true, 3), (27, true, 1), (28, true, 1), (31, true, 1), (33, true, 1), (35, true, 1), (41, true, 1), (42, true, 2), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (51, true, 1), (52, true, 1), (53, true, 1), (58, true, 1), (60, true, 1), (61, true, 5), (62, false, 6), (63, false, 1), (64, false, 3), (66, true, 4), (67, false, 2)])
    (bcert := [(1188, false, 1), (1189, false, 1), (1190, false, 1), (1192, false, 1), (1196, false, 1), (1197, false, 1), (1198, false, 1), (1204, false, 1), (1206, false, 1), (1208, false, 1), (1220, false, 1), (1222, false, 1), (1224, false, 1), (1228, false, 1), (1230, false, 1), (1236, false, 1), (1238, false, 1), (1240, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse21_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse21)
    (cert := [(0, true, 18), (1, true, 14), (2, true, 8), (3, true, 16), (5, true, 2), (6, true, 4), (8, true, 2), (10, true, 4), (11, true, 14), (12, true, 22), (13, true, 12), (15, true, 10), (16, true, 8), (17, true, 12), (18, true, 20), (20, true, 2), (22, true, 2), (24, true, 2), (25, true, 4), (26, true, 16), (27, true, 8), (28, true, 8), (29, true, 2), (30, true, 4), (31, true, 4), (32, true, 2), (34, true, 6), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 4), (39, true, 4), (40, true, 1), (41, true, 18), (42, true, 20), (43, true, 2), (44, true, 8), (49, true, 2), (50, true, 4), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 4), (55, true, 4), (56, true, 4), (57, true, 4), (58, true, 4), (59, true, 4), (60, true, 2), (61, true, 30), (62, false, 12), (63, false, 14), (64, false, 20), (65, true, 2), (66, true, 36), (67, true, 10), (68, false, 8)])
    (bcert := [(1188, false, 4), (1189, false, 4), (1190, false, 4), (1192, false, 4), (1193, false, 2), (1196, false, 4), (1197, false, 4), (1198, false, 4), (1204, false, 4), (1206, false, 4), (1220, false, 4), (1221, false, 2), (1222, false, 4), (1224, false, 4), (1225, false, 2), (1228, false, 4), (1229, false, 2), (1230, false, 4), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1257, false, 2), (1260, false, 4), (1261, false, 4), (1262, false, 4), (1268, false, 4), (1270, false, 4), (1284, false, 4), (1285, false, 2), (1286, false, 4), (1288, false, 4), (1289, false, 2), (1292, false, 4), (1293, false, 2), (1294, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse21_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
