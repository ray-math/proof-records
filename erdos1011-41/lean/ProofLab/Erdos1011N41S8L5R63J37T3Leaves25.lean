import ProofLab.Erdos1011N41S8L5R63J37T3Sparse25

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf50 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1193, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1193, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse25)
    (cert := [(0, true, 1), (1, true, 5), (3, true, 6), (4, true, 6), (5, true, 6), (8, true, 1), (9, true, 1), (10, true, 1), (11, true, 6), (12, true, 6), (13, true, 6), (16, true, 6), (19, true, 24), (20, true, 1), (21, true, 6), (23, true, 1), (25, true, 1), (28, true, 6), (31, true, 6), (32, true, 5), (33, true, 3), (34, true, 6), (35, true, 5), (36, true, 5), (38, true, 2), (40, true, 2), (41, true, 5), (43, true, 2), (44, true, 6), (46, true, 6), (47, true, 12), (48, true, 1), (52, true, 1), (54, true, 1), (55, true, 2), (56, true, 6), (57, true, 6), (58, true, 6), (79, true, 6), (81, false, 24), (83, true, 12), (85, true, 6), (87, true, 1), (90, true, 3), (91, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse25_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf51 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1193, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1193, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse25)
    (cert := [(0, true, 71), (2, true, 44), (3, true, 116), (5, true, 89), (6, true, 44), (7, true, 28), (8, true, 9), (9, true, 9), (10, true, 9), (13, true, 72), (14, true, 89), (15, true, 116), (17, true, 88), (18, true, 79), (19, true, 476), (20, true, 9), (21, true, 14), (22, true, 17), (23, true, 9), (24, true, 13), (25, true, 9), (26, true, 57), (27, true, 17), (28, true, 61), (29, true, 44), (30, true, 14), (31, true, 57), (32, true, 35), (33, true, 80), (34, true, 61), (35, true, 35), (36, true, 18), (37, true, 44), (39, true, 18), (41, true, 53), (42, true, 32), (44, true, 61), (45, true, 44), (47, true, 105), (49, true, 53), (50, true, 12), (51, true, 2), (53, true, 9), (54, true, 9), (55, true, 13), (56, true, 72), (57, true, 89), (58, true, 44), (59, true, 44), (60, true, 17), (61, true, 13), (62, true, 17), (63, true, 17), (64, true, 44), (65, true, 14), (66, true, 17), (67, true, 17), (68, true, 44), (69, true, 14), (70, true, 17), (71, true, 17), (72, true, 44), (73, true, 14), (74, true, 30), (75, true, 14), (76, true, 13), (77, true, 14), (78, true, 31), (79, true, 57), (80, false, 17), (81, false, 476), (84, true, 57), (85, true, 14), (86, true, 233), (87, true, 62), (88, false, 44), (89, true, 167)])
    (bcert := [(1188, false, 44), (1189, false, 44), (1190, false, 44), (1192, false, 44), (1196, false, 44), (1198, false, 44), (1204, false, 44), (1206, false, 16), (1208, false, 44), (1220, false, 44), (1221, false, 44), (1222, false, 44), (1224, false, 44), (1225, false, 44), (1228, false, 44), (1230, false, 44), (1236, false, 44), (1238, false, 16), (1240, false, 44), (1252, false, 14), (1253, false, 14), (1254, false, 14), (1256, false, 14), (1260, false, 14), (1262, false, 14), (1268, false, 14), (1270, false, 14), (1284, false, 14), (1288, false, 14), (1316, false, 14), (1320, false, 14), (1348, false, 14), (1352, false, 14)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse25_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
