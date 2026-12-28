import ProofLab.Erdos1011N41S8L5R63J37T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse3)
    (cert := [(0, true, 11), (1, true, 10), (2, true, 11), (3, true, 1), (4, true, 5), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 2), (11, true, 1), (12, true, 5), (13, true, 5), (15, true, 5), (19, true, 47), (20, true, 5), (21, true, 10), (22, true, 35), (24, true, 5), (25, true, 10), (26, true, 5), (27, true, 6), (28, true, 10), (33, true, 15), (34, true, 10), (35, true, 25), (36, true, 1), (37, true, 10), (38, true, 6), (39, true, 9), (41, true, 10), (42, true, 10), (43, true, 1), (45, true, 3), (46, true, 7), (47, true, 20), (49, true, 1), (50, true, 6), (51, true, 1), (52, true, 1), (60, true, 5), (61, true, 11), (62, true, 10), (63, true, 10), (65, true, 2), (68, true, 1), (70, true, 1), (71, true, 1), (72, true, 1), (73, true, 1), (74, true, 1), (75, true, 1), (76, true, 1), (77, true, 1), (79, false, 40), (80, false, 47), (81, false, 10), (82, true, 10), (83, true, 30), (85, false, 5), (86, true, 21)])
    (bcert := [(1188, false, 1), (1189, false, 1), (1190, false, 1), (1192, false, 1), (1193, false, 1), (1196, false, 1), (1198, false, 1), (1204, false, 1), (1206, false, 1), (1208, false, 1), (1220, false, 1), (1221, false, 1), (1224, false, 1), (1225, false, 1), (1236, false, 1), (1240, false, 1), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1257, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1270, false, 1), (1272, false, 1), (1284, false, 1), (1285, false, 1), (1288, false, 1), (1289, false, 1), (1300, false, 1), (1304, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse3)
    (cert := [(0, true, 18), (1, true, 9), (2, true, 17), (5, true, 9), (9, true, 8), (10, true, 1), (11, true, 1), (12, true, 4), (13, true, 4), (14, true, 8), (15, true, 4), (16, true, 1), (17, true, 8), (18, true, 1), (19, true, 70), (20, true, 4), (22, true, 39), (23, true, 8), (24, true, 18), (28, true, 8), (29, true, 8), (30, true, 1), (31, true, 4), (32, true, 4), (33, true, 4), (34, true, 8), (35, true, 31), (36, true, 9), (37, true, 9), (39, true, 12), (40, true, 8), (42, true, 8), (43, true, 1), (44, true, 8), (47, true, 16), (48, true, 1), (50, true, 13), (51, true, 2), (52, true, 1), (53, true, 10), (54, true, 1), (55, true, 17), (56, true, 14), (57, true, 18), (58, true, 17), (59, true, 33), (60, true, 4), (61, true, 10), (62, true, 11), (63, true, 8), (64, true, 8), (65, true, 2), (66, true, 1), (67, true, 1), (68, true, 1), (69, true, 1), (70, true, 1), (71, true, 1), (72, true, 1), (73, true, 2), (74, true, 1), (75, true, 1), (76, true, 1), (77, true, 1), (78, true, 1), (79, false, 43), (80, false, 70), (81, false, 9), (83, true, 35), (84, true, 14), (85, true, 106)])
    (bcert := [(1188, false, 1), (1189, false, 1), (1190, false, 1), (1192, false, 1), (1193, false, 1), (1196, false, 1), (1204, false, 1), (1206, false, 1), (1208, false, 1), (1220, false, 1), (1221, false, 1), (1224, false, 1), (1225, false, 1), (1236, false, 1), (1240, false, 1), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1257, false, 1), (1260, false, 1), (1268, false, 1), (1270, false, 1), (1272, false, 1), (1284, false, 1), (1285, false, 1), (1288, false, 1), (1289, false, 1), (1300, false, 1), (1304, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
