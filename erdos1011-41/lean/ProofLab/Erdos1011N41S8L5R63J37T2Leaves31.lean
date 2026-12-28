import ProofLab.Erdos1011N41S8L5R63J37T2Sparse31

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf62 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse31)
    (cert := [(0, true, 3), (2, true, 1), (3, true, 4), (4, true, 4), (5, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (18, true, 1), (20, true, 4), (21, true, 28), (23, true, 2), (24, true, 2), (25, true, 11), (26, true, 4), (30, true, 1), (31, true, 2), (33, true, 4), (36, true, 1), (37, true, 2), (39, true, 11), (41, true, 4), (42, true, 9), (45, true, 6), (46, true, 2), (48, true, 1), (50, true, 1), (52, true, 1), (53, true, 2), (56, true, 1), (59, true, 2), (60, true, 2), (62, true, 3), (64, true, 1), (67, true, 4), (68, true, 4), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 2), (74, true, 2), (75, true, 2), (76, true, 2), (81, true, 2), (82, true, 2), (83, true, 2), (85, true, 2), (86, true, 2), (88, true, 9), (89, true, 4), (90, false, 30), (91, true, 9), (92, false, 15)])
    (bcert := [(1188, false, 2), (1189, false, 2), (1190, false, 2), (1192, false, 2), (1193, false, 2), (1196, false, 2), (1197, false, 2), (1198, false, 2), (1204, false, 2), (1206, false, 2), (1220, false, 2), (1221, false, 2), (1222, false, 2), (1224, false, 2), (1225, false, 2), (1228, false, 2), (1229, false, 2), (1230, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse31_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf63 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse31)
    (cert := [(0, true, 28), (1, true, 7), (3, true, 28), (4, true, 13), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 1), (9, true, 14), (10, true, 7), (11, true, 1), (12, true, 7), (14, true, 7), (16, true, 1), (17, true, 1), (18, true, 2), (19, true, 13), (20, true, 14), (21, true, 76), (22, true, 1), (23, true, 7), (25, true, 7), (27, true, 149), (28, true, 1), (29, true, 1), (30, true, 15), (32, true, 1), (33, true, 21), (34, true, 1), (35, true, 2), (36, true, 13), (37, true, 7), (38, true, 7), (39, true, 28), (40, true, 14), (41, true, 14), (43, true, 21), (44, true, 21), (45, true, 14), (47, true, 1), (48, true, 15), (49, true, 14), (51, true, 15), (54, true, 29), (55, true, 14), (57, true, 22), (58, true, 14), (61, true, 14), (63, true, 8), (65, true, 1), (66, true, 6), (67, true, 27), (68, true, 28), (69, true, 14), (70, true, 28), (73, true, 14), (77, true, 14), (78, true, 14), (79, true, 14), (80, true, 14), (82, true, 14), (84, true, 14), (85, true, 14), (87, true, 14), (88, true, 21), (89, true, 14), (90, false, 83), (92, true, 21), (94, false, 149)])
    (bcert := [(1188, false, 14), (1189, false, 14), (1190, false, 14), (1192, false, 14), (1193, false, 14), (1196, false, 14), (1198, false, 14), (1204, false, 14), (1206, false, 14), (1208, false, 14), (1220, false, 14), (1221, false, 14), (1224, false, 14), (1225, false, 14), (1236, false, 14), (1240, false, 14), (1252, false, 14), (1253, false, 14), (1254, false, 14), (1256, false, 14), (1257, false, 14), (1260, false, 14), (1262, false, 14), (1268, false, 14), (1270, false, 14), (1272, false, 14), (1284, false, 14), (1285, false, 14), (1288, false, 14), (1289, false, 14), (1300, false, 14), (1304, false, 14)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse31_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
