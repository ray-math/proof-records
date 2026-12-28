import ProofLab.Erdos1011N41S8L5R63J37T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse2)
    (cert := [(0, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (6, true, 1), (8, true, 1), (10, true, 3), (12, true, 1), (13, true, 2), (14, true, 1), (15, true, 21), (16, true, 1), (17, true, 1), (18, true, 7), (19, true, 10), (22, true, 4), (24, true, 6), (25, true, 4), (26, true, 6), (28, true, 4), (30, true, 6), (32, true, 1), (33, true, 3), (34, true, 4), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 8), (42, true, 2), (45, true, 2), (46, true, 2), (47, true, 1), (49, true, 1), (60, false, 12), (61, false, 21), (62, false, 4), (63, true, 1), (64, true, 5), (65, false, 12)])
    (bcert := [(166, false, 1), (180, false, 1), (230, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse2)
    (cert := [(0, true, 22), (1, true, 33), (2, true, 17), (3, true, 22), (5, true, 7), (6, true, 17), (7, true, 17), (8, true, 10), (9, true, 2), (10, true, 15), (11, true, 5), (12, true, 16), (13, true, 16), (14, true, 16), (15, true, 202), (16, true, 16), (17, true, 17), (18, true, 84), (20, true, 54), (21, true, 32), (22, true, 32), (23, true, 1), (24, true, 47), (25, true, 32), (26, true, 67), (27, true, 5), (28, true, 32), (29, true, 6), (31, true, 42), (32, true, 32), (34, true, 32), (35, true, 5), (37, true, 15), (38, true, 17), (40, true, 64), (41, true, 5), (42, true, 21), (43, true, 5), (44, true, 5), (46, true, 16), (47, true, 22), (48, true, 22), (49, true, 17), (50, true, 10), (51, true, 5), (52, true, 5), (53, true, 5), (54, true, 5), (55, true, 5), (56, true, 5), (57, true, 5), (58, true, 5), (59, true, 5), (60, false, 115), (61, false, 202), (62, false, 32), (63, true, 17), (64, true, 68), (65, true, 38), (66, false, 16), (67, false, 32)])
    (bcert := [(1188, false, 5), (1189, false, 5), (1190, false, 5), (1192, false, 5), (1193, false, 5), (1196, false, 5), (1198, false, 5), (1204, false, 5), (1206, false, 5), (1208, false, 5), (1220, false, 5), (1221, false, 5), (1224, false, 5), (1225, false, 5), (1236, false, 5), (1240, false, 5), (1252, false, 5), (1253, false, 5), (1254, false, 5), (1256, false, 5), (1257, false, 5), (1260, false, 5), (1262, false, 5), (1268, false, 5), (1270, false, 5), (1272, false, 5), (1284, false, 5), (1285, false, 5), (1288, false, 5), (1289, false, 5), (1300, false, 5), (1304, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
