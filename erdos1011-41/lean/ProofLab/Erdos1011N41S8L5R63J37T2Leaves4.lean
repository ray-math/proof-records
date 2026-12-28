import ProofLab.Erdos1011N41S8L5R63J37T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse4)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 1), (3, true, 3), (4, true, 4), (6, true, 4), (7, true, 4), (8, true, 3), (9, true, 2), (12, true, 3), (13, true, 3), (17, true, 3), (19, true, 4), (20, true, 4), (21, true, 4), (24, true, 32), (25, true, 3), (26, true, 3), (28, true, 3), (30, true, 6), (34, true, 1), (35, true, 8), (36, true, 6), (37, true, 2), (39, true, 2), (43, true, 4), (45, true, 2), (46, true, 6), (48, true, 4), (49, true, 2), (50, true, 12), (52, true, 1), (53, true, 2), (57, true, 1), (58, true, 2), (60, true, 3), (62, true, 4), (63, true, 4), (83, false, 11), (84, false, 32), (85, true, 6), (86, false, 6), (87, false, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse4)
    (cert := [(0, true, 57), (2, true, 151), (4, true, 60), (5, true, 3), (6, true, 48), (7, true, 45), (9, true, 1), (10, true, 3), (11, true, 12), (12, true, 44), (13, true, 44), (14, true, 3), (15, true, 12), (16, true, 30), (17, true, 44), (18, true, 42), (19, true, 51), (20, true, 54), (21, true, 54), (22, true, 3), (23, true, 6), (24, true, 365), (25, true, 44), (26, true, 44), (27, true, 42), (28, true, 44), (29, true, 42), (30, true, 46), (31, true, 3), (32, true, 3), (33, true, 144), (36, true, 46), (37, true, 35), (38, true, 9), (40, true, 10), (41, true, 10), (42, true, 230), (44, true, 91), (46, true, 46), (47, true, 6), (48, true, 1), (49, true, 45), (50, true, 92), (51, true, 6), (52, true, 27), (53, true, 26), (54, true, 6), (55, true, 9), (56, true, 44), (59, true, 21), (60, true, 2), (61, true, 57), (62, true, 60), (63, true, 45), (64, true, 12), (65, true, 3), (66, true, 3), (67, true, 6), (68, true, 3), (69, true, 3), (70, true, 9), (71, true, 3), (72, true, 6), (73, true, 6), (74, true, 9), (75, true, 6), (76, true, 9), (77, true, 6), (78, true, 3), (79, true, 3), (80, true, 3), (81, true, 6), (82, true, 3), (83, false, 125), (84, false, 365), (85, true, 113), (86, false, 88), (87, true, 160), (88, false, 234)])
    (bcert := [(1188, false, 6), (1189, false, 6), (1190, false, 6), (1192, false, 6), (1193, false, 6), (1196, false, 6), (1198, false, 6), (1204, false, 6), (1208, false, 6), (1220, false, 6), (1221, false, 6), (1224, false, 6), (1225, false, 6), (1236, false, 6), (1240, false, 6), (1252, false, 9), (1253, false, 9), (1254, false, 9), (1256, false, 9), (1257, false, 6), (1260, false, 9), (1262, false, 9), (1268, false, 9), (1270, false, 9), (1272, false, 6), (1284, false, 9), (1285, false, 6), (1288, false, 9), (1289, false, 6), (1300, false, 6), (1304, false, 6), (1316, false, 3), (1320, false, 3), (1348, false, 3), (1352, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
