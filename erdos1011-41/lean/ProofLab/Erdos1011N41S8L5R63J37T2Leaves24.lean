import ProofLab.Erdos1011N41S8L5R63J37T2Sparse24

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf48 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse24)
    (cert := [(0, true, 10), (1, true, 9), (2, true, 32), (4, true, 35), (5, true, 9), (7, true, 4), (8, true, 34), (9, true, 35), (10, true, 4), (11, true, 27), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 5), (16, true, 1), (17, true, 289), (18, true, 2), (19, true, 4), (20, true, 29), (21, true, 2), (22, true, 2), (23, true, 64), (24, true, 29), (25, true, 33), (26, true, 59), (30, true, 30), (32, true, 6), (33, true, 34), (34, true, 32), (35, true, 91), (36, true, 35), (37, true, 1), (38, true, 4), (39, true, 3), (40, true, 3), (42, true, 4), (44, true, 34), (45, true, 4), (46, true, 38), (48, true, 33), (49, true, 2), (50, true, 2), (51, true, 9), (52, true, 39), (53, true, 4), (54, true, 31), (55, true, 1), (56, true, 29), (57, true, 29), (58, true, 29), (59, true, 30), (60, true, 30), (61, true, 1), (62, true, 30), (63, true, 30), (64, true, 31), (65, true, 1), (66, true, 30), (67, true, 1), (68, true, 30), (69, true, 152), (70, false, 289), (71, false, 9), (72, true, 4), (73, true, 64), (74, false, 59)])
    (bcert := [(1188, false, 30), (1189, false, 30), (1190, false, 30), (1192, false, 30), (1196, false, 30), (1197, false, 29), (1198, false, 30), (1204, false, 30), (1206, false, 30), (1208, false, 30), (1220, false, 30), (1222, false, 30), (1224, false, 30), (1228, false, 30), (1230, false, 30), (1236, false, 30), (1238, false, 30), (1240, false, 30), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1270, false, 1), (1272, false, 1), (1284, false, 1), (1286, false, 1), (1288, false, 1), (1292, false, 1), (1294, false, 1), (1300, false, 1), (1302, false, 1), (1304, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse24_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf49 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse24)
    (cert := [(0, true, 2), (1, true, 3), (2, true, 10), (3, true, 1), (4, true, 2), (5, true, 3), (6, true, 2), (8, true, 2), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (17, true, 18), (18, true, 1), (19, true, 2), (21, true, 1), (22, true, 1), (25, true, 2), (27, true, 2), (28, true, 1), (29, true, 2), (31, true, 9), (33, true, 2), (34, true, 1), (36, true, 10), (38, true, 2), (39, true, 1), (40, true, 1), (41, true, 1), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 4), (47, true, 1), (49, true, 1), (50, true, 1), (51, true, 3), (52, true, 3), (53, true, 2), (69, true, 8), (70, false, 18), (71, false, 3), (72, true, 2), (74, true, 5), (75, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse24_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
