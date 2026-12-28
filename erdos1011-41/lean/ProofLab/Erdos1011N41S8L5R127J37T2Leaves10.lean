import ProofLab.Erdos1011N41S8L5R127J37T2Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse10)
    (cert := [(0, true, 38), (1, true, 35), (2, true, 9), (3, true, 17), (6, true, 6), (7, true, 6), (8, true, 6), (10, true, 3), (11, true, 33), (12, true, 41), (13, true, 88), (14, true, 32), (15, true, 176), (16, true, 17), (17, true, 6), (18, true, 14), (19, true, 17), (21, true, 17), (22, true, 6), (23, true, 18), (24, true, 18), (25, true, 32), (26, true, 40), (27, true, 6), (28, true, 21), (29, true, 6), (30, true, 16), (35, true, 6), (36, true, 6), (37, true, 6), (38, true, 6), (39, true, 5), (40, true, 23), (41, true, 15), (42, true, 39), (43, true, 6), (44, true, 3), (45, true, 2), (46, true, 2), (47, true, 2), (49, true, 3), (50, true, 6), (52, true, 3), (54, true, 6), (55, true, 12), (56, true, 12), (57, true, 20), (58, true, 5), (59, true, 2), (60, true, 11), (61, true, 5), (62, true, 6), (63, true, 6), (64, true, 20), (65, true, 3), (67, true, 24), (68, true, 27), (69, true, 6), (70, true, 3), (71, true, 12), (72, true, 2), (76, true, 6), (77, true, 6), (78, true, 20), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 6), (84, true, 6), (85, true, 20), (86, true, 12), (87, true, 2), (88, true, 12), (89, true, 6), (92, true, 74), (93, false, 176), (94, true, 40), (96, true, 77), (97, true, 21), (98, false, 88), (99, false, 19)])
    (bcert := [(1252, false, 12), (1253, false, 12), (1254, false, 12), (1256, false, 12), (1257, false, 12), (1260, false, 12), (1262, false, 6), (1268, false, 12), (1272, false, 10), (1284, false, 12), (1285, false, 10), (1286, false, 12), (1288, false, 10), (1289, false, 10), (1292, false, 12), (1294, false, 6), (1300, false, 12), (1304, false, 10), (1316, false, 12), (1318, false, 6), (1324, false, 12), (1326, false, 6), (1348, false, 12), (1350, false, 6), (1356, false, 12), (1358, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse10)
    (cert := [(0, true, 34), (1, true, 38), (2, true, 30), (4, true, 12), (5, true, 10), (6, true, 2), (7, true, 8), (8, true, 4), (9, true, 2), (10, true, 14), (11, true, 50), (12, true, 38), (13, true, 38), (14, true, 20), (15, true, 176), (16, true, 24), (18, true, 8), (19, true, 24), (20, true, 12), (21, true, 24), (22, true, 12), (23, true, 12), (24, true, 12), (25, true, 20), (27, true, 10), (28, true, 28), (29, true, 10), (31, true, 26), (32, true, 26), (33, true, 12), (34, true, 6), (36, true, 10), (37, true, 6), (38, true, 14), (40, true, 38), (41, true, 20), (42, true, 42), (43, true, 10), (44, true, 4), (47, true, 6), (48, true, 4), (51, true, 6), (52, true, 4), (53, true, 6), (55, true, 6), (56, true, 6), (57, true, 8), (58, true, 12), (60, true, 22), (61, true, 12), (64, true, 8), (65, true, 3), (66, true, 4), (67, true, 26), (68, true, 42), (69, true, 14), (71, true, 12), (73, true, 4), (74, true, 4), (75, true, 4), (78, true, 8), (79, true, 12), (81, true, 12), (82, true, 12), (85, true, 8), (86, true, 12), (87, true, 8), (90, true, 12), (91, true, 4), (92, true, 88), (93, false, 176), (96, true, 100), (97, true, 28), (98, false, 38), (99, true, 64)])
    (bcert := [(1252, false, 12), (1253, false, 12), (1254, false, 12), (1256, false, 12), (1257, false, 12), (1260, false, 12), (1261, false, 8), (1268, false, 12), (1272, false, 4), (1284, false, 12), (1285, false, 4), (1286, false, 12), (1288, false, 4), (1289, false, 4), (1292, false, 12), (1300, false, 12), (1304, false, 4), (1316, false, 12), (1318, false, 12), (1320, false, 12), (1348, false, 12), (1350, false, 12), (1352, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
