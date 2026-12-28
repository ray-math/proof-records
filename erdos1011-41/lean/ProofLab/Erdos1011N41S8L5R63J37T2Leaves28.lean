import ProofLab.Erdos1011N41S8L5R63J37T2Sparse28

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf56 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse28)
    (cert := [(0, true, 20), (1, true, 26), (2, true, 28), (3, true, 12), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 8), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 1), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 1), (18, true, 76), (19, true, 2), (20, true, 2), (21, true, 118), (23, true, 8), (24, true, 4), (25, true, 8), (26, true, 8), (27, true, 8), (28, true, 6), (29, true, 12), (30, true, 10), (31, true, 26), (32, true, 12), (33, true, 4), (36, true, 20), (38, true, 16), (39, true, 12), (40, true, 4), (41, true, 16), (42, true, 10), (44, true, 16), (46, true, 16), (48, true, 18), (50, true, 2), (51, true, 20), (52, true, 28), (53, true, 4), (54, true, 1), (55, true, 23), (58, true, 7), (59, true, 7), (60, true, 7), (61, true, 7), (62, true, 8), (63, true, 15), (64, true, 15), (65, true, 15), (66, true, 8), (67, true, 8), (68, true, 8), (69, true, 15), (70, true, 15), (71, true, 15), (72, true, 8), (73, true, 15), (74, true, 15), (75, true, 8), (76, true, 42), (77, false, 76), (78, true, 56), (79, false, 22), (80, false, 120)])
    (bcert := [(1188, false, 15), (1189, false, 15), (1190, false, 15), (1192, false, 15), (1193, false, 7), (1196, false, 15), (1197, false, 15), (1198, false, 15), (1204, false, 15), (1208, false, 15), (1220, false, 15), (1221, false, 7), (1222, false, 15), (1224, false, 15), (1225, false, 7), (1228, false, 15), (1229, false, 7), (1230, false, 15), (1236, false, 15), (1240, false, 15), (1252, false, 8), (1253, false, 8), (1254, false, 8), (1256, false, 8), (1260, false, 8), (1261, false, 8), (1262, false, 8), (1268, false, 8), (1270, false, 8), (1284, false, 8), (1286, false, 8), (1288, false, 8), (1292, false, 8), (1294, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse28_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf57 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse28)
    (cert := [(0, true, 12), (1, true, 15), (2, true, 16), (3, true, 6), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 6), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 6), (14, true, 12), (15, true, 12), (16, true, 12), (17, true, 6), (18, true, 40), (19, true, 1), (20, true, 1), (22, true, 64), (24, true, 2), (28, true, 3), (29, true, 6), (30, true, 5), (31, true, 15), (32, true, 68), (33, true, 2), (34, true, 62), (35, true, 12), (37, true, 10), (39, true, 6), (40, true, 2), (41, true, 8), (42, true, 5), (43, true, 10), (45, true, 10), (47, true, 9), (49, true, 2), (50, true, 1), (51, true, 12), (52, true, 16), (53, true, 2), (55, true, 14), (56, true, 6), (57, true, 6), (62, true, 4), (63, true, 10), (64, true, 10), (65, true, 10), (66, true, 4), (67, true, 4), (68, true, 4), (69, true, 10), (70, true, 10), (71, true, 10), (72, true, 10), (73, true, 4), (74, true, 10), (75, true, 4), (76, true, 85), (77, false, 40), (78, true, 34), (79, false, 75), (80, true, 63)])
    (bcert := [(1188, false, 4), (1189, false, 4), (1190, false, 4), (1192, false, 4), (1196, false, 4), (1197, false, 4), (1198, false, 4), (1204, false, 4), (1208, false, 4), (1220, false, 4), (1222, false, 4), (1224, false, 4), (1228, false, 4), (1230, false, 4), (1236, false, 4), (1240, false, 4), (1252, false, 10), (1253, false, 10), (1254, false, 10), (1256, false, 10), (1257, false, 6), (1260, false, 10), (1261, false, 10), (1262, false, 10), (1268, false, 10), (1270, false, 10), (1284, false, 10), (1285, false, 6), (1286, false, 10), (1288, false, 10), (1289, false, 6), (1292, false, 10), (1293, false, 6), (1294, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse28_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
