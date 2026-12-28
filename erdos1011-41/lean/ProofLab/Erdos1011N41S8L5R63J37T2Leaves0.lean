import ProofLab.Erdos1011N41S8L5R63J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse0)
    (cert := [(4, true, 6), (5, true, 1), (6, true, 2), (7, true, 53), (8, true, 66), (11, true, 2), (12, true, 38), (13, true, 6), (14, true, 6), (15, true, 28), (16, true, 2), (17, true, 2), (18, true, 1), (19, true, 2), (20, true, 38), (21, true, 1), (22, true, 1), (24, true, 40), (25, true, 89), (29, true, 1), (30, true, 1), (31, true, 328), (32, true, 1), (33, true, 468), (34, true, 40), (35, true, 1), (36, true, 1), (37, true, 40), (38, true, 40), (39, true, 80), (40, true, 1), (41, true, 1), (42, true, 40), (43, true, 1), (44, true, 40), (45, true, 40), (46, true, 80), (47, true, 65), (48, true, 5), (49, true, 2), (50, true, 5), (51, true, 5), (52, true, 31), (53, true, 2), (54, true, 1), (55, true, 40), (57, true, 80), (59, true, 3), (60, true, 2), (61, true, 80), (62, true, 120), (63, true, 5), (65, true, 45), (67, true, 4), (68, true, 1), (70, true, 4), (71, true, 41), (72, true, 1), (74, true, 19), (76, true, 67), (77, true, 2), (78, true, 8), (79, true, 4), (80, true, 4), (81, true, 4), (82, true, 4), (83, true, 4), (84, true, 4), (85, true, 4), (86, true, 4), (87, true, 4), (88, false, 106), (89, false, 328), (90, false, 80), (91, false, 468), (92, false, 129)])
    (bcert := [(1188, false, 4), (1189, false, 4), (1190, false, 4), (1192, false, 4), (1193, false, 4), (1196, false, 4), (1198, false, 4), (1204, false, 4), (1206, false, 4), (1208, false, 4), (1220, false, 4), (1221, false, 4), (1224, false, 4), (1225, false, 4), (1236, false, 4), (1240, false, 4), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1257, false, 4), (1260, false, 4), (1262, false, 4), (1268, false, 4), (1270, false, 4), (1272, false, 4), (1284, false, 4), (1285, false, 4), (1288, false, 4), (1289, false, 4), (1300, false, 4), (1304, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse0)
    (cert := [(0, true, 37), (1, true, 5), (2, true, 10), (3, true, 14), (4, true, 13), (5, true, 5), (6, true, 10), (8, true, 21), (9, true, 10), (10, true, 1), (13, true, 5), (16, true, 3), (18, true, 5), (19, true, 5), (21, true, 5), (22, true, 5), (23, true, 5), (26, true, 39), (27, true, 39), (28, true, 29), (31, true, 70), (32, true, 5), (33, true, 86), (34, true, 5), (35, true, 5), (36, true, 5), (37, true, 5), (38, true, 5), (39, true, 15), (42, true, 5), (44, true, 15), (45, true, 5), (46, true, 15), (47, true, 16), (48, true, 3), (49, true, 10), (50, true, 7), (51, true, 8), (53, true, 10), (56, true, 5), (57, true, 15), (58, true, 1), (60, true, 2), (61, true, 15), (62, true, 25), (64, true, 3), (65, true, 13), (66, true, 3), (69, true, 3), (71, true, 10), (73, true, 5), (75, true, 42), (76, true, 42), (77, true, 10), (78, true, 6), (79, true, 3), (80, true, 3), (81, true, 3), (82, true, 3), (83, true, 3), (84, true, 3), (85, true, 3), (86, true, 3), (87, true, 3), (88, false, 31), (89, false, 70), (90, false, 44), (91, false, 86), (92, true, 73)])
    (bcert := [(1188, false, 3), (1189, false, 3), (1190, false, 3), (1192, false, 3), (1193, false, 3), (1196, false, 3), (1198, false, 3), (1204, false, 3), (1206, false, 3), (1208, false, 3), (1220, false, 3), (1221, false, 3), (1224, false, 3), (1225, false, 3), (1236, false, 3), (1240, false, 3), (1252, false, 3), (1253, false, 3), (1254, false, 3), (1256, false, 3), (1257, false, 3), (1260, false, 3), (1262, false, 3), (1268, false, 3), (1270, false, 3), (1272, false, 3), (1284, false, 3), (1285, false, 3), (1288, false, 3), (1289, false, 3), (1300, false, 3), (1304, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
