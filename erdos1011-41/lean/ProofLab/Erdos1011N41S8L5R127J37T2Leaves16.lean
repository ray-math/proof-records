import ProofLab.Erdos1011N41S8L5R127J37T2Sparse16

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse16)
    (cert := [(0, true, 9), (1, true, 5), (2, true, 5), (3, true, 5), (4, true, 14), (6, true, 13), (7, true, 14), (10, true, 13), (11, true, 5), (12, true, 4), (14, true, 14), (15, true, 1), (17, true, 1), (18, true, 14), (19, true, 1), (22, true, 13), (23, true, 1), (25, true, 7), (26, true, 3), (27, true, 13), (28, true, 1), (32, true, 130), (34, true, 9), (36, true, 19), (38, true, 9), (40, true, 13), (43, true, 19), (45, true, 13), (46, true, 5), (47, true, 37), (49, true, 6), (50, true, 4), (55, true, 1), (56, true, 8), (57, true, 9), (59, true, 10), (67, true, 10), (68, true, 9), (70, true, 28), (73, true, 1), (79, true, 9), (80, true, 13), (82, true, 13), (85, true, 1), (97, true, 15), (98, true, 13), (99, false, 130), (100, true, 4), (101, true, 13)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse16_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse16)
    (cert := [(0, true, 645), (4, true, 743), (5, true, 202), (6, true, 99), (7, true, 642), (8, true, 122), (9, true, 475), (11, true, 322), (13, true, 713), (14, true, 153), (15, true, 30), (16, true, 169), (17, true, 60), (18, true, 705), (19, true, 705), (20, true, 38), (21, true, 101), (22, true, 582), (23, true, 30), (24, true, 30), (25, true, 79), (26, true, 454), (28, true, 30), (29, true, 131), (30, true, 169), (31, true, 131), (33, true, 358), (34, true, 473), (35, true, 6486), (37, true, 866), (38, true, 473), (39, true, 80), (40, true, 473), (41, true, 118), (42, true, 71), (43, true, 254), (44, true, 612), (45, true, 866), (48, true, 1732), (49, true, 473), (51, true, 71), (52, true, 2), (53, true, 137), (54, true, 544), (57, true, 473), (58, true, 80), (60, true, 503), (61, true, 80), (62, true, 80), (63, true, 80), (64, true, 118), (65, true, 101), (66, true, 473), (69, true, 473), (71, true, 1369), (72, true, 11), (74, true, 69), (75, true, 101), (76, true, 139), (77, true, 181), (78, true, 40), (79, true, 393), (81, true, 522), (82, true, 544), (83, true, 71), (84, true, 38), (86, true, 30), (87, true, 30), (88, true, 30), (89, true, 30), (90, true, 30), (91, true, 30), (92, true, 30), (93, true, 30), (94, true, 30), (95, true, 30), (96, true, 30), (97, true, 1410), (98, true, 582), (99, true, 358), (100, false, 6486)])
    (bcert := [(1252, false, 30), (1253, false, 30), (1254, false, 30), (1256, false, 30), (1260, false, 30), (1261, false, 30), (1262, false, 30), (1268, false, 30), (1284, false, 30), (1286, false, 30), (1288, false, 30), (1292, false, 30), (1294, false, 30), (1316, false, 30), (1317, false, 30), (1318, false, 30), (1324, false, 30), (1325, false, 30), (1326, false, 30), (1348, false, 30), (1350, false, 30), (1356, false, 30), (1358, false, 30)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse16_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
