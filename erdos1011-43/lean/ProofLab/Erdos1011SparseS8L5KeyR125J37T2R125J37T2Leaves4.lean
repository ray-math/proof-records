import ProofLab.Erdos1011SparseS8L5KeyR125J37T2R125J37T2Sparse4

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t2_sparse4)
    (cert := [(0, true, 49), (1, true, 120), (4, true, 156), (5, true, 46), (6, true, 159), (11, true, 12), (12, true, 12), (13, true, 30), (17, true, 70), (18, true, 12), (19, true, 39), (20, true, 79), (22, true, 267), (24, true, 77), (27, true, 39), (28, true, 190), (29, true, 238), (31, true, 48), (33, true, 118), (35, true, 120), (36, true, 30), (38, true, 12), (39, true, 132), (41, true, 190), (42, true, 132), (46, true, 30), (47, true, 30), (49, true, 30), (50, true, 90), (52, true, 60), (55, true, 44), (56, true, 4), (59, true, 12), (60, true, 156), (61, true, 238), (62, true, 156), (64, true, 24), (65, true, 24), (69, true, 42), (72, true, 48), (75, true, 12), (78, true, 18), (79, true, 30), (80, true, 168), (81, true, 206), (82, true, 120), (84, true, 166), (87, true, 48), (91, true, 48), (92, true, 118), (93, true, 48), (95, true, 9), (97, true, 70), (99, true, 39), (101, true, 418), (102, true, 267), (103, false, 116), (104, true, 428), (105, true, 120), (106, true, 178)])
    (bcert := [(1126, false, 48), (1134, false, 48), (1142, false, 48), (1158, false, 48), (1166, false, 48), (1190, false, 48), (1198, false, 48), (1206, false, 48), (1222, false, 48), (1230, false, 48), (1252, false, 118), (1253, false, 118), (1256, false, 118), (1257, false, 79), (1260, false, 118), (1261, false, 48), (1268, false, 118), (1272, false, 109), (1284, false, 118), (1285, false, 48), (1288, false, 9), (1289, false, 9), (1292, false, 118), (1293, false, 48), (1300, false, 70), (1316, false, 118), (1317, false, 48), (1320, false, 48), (1321, false, 9), (1324, false, 118), (1325, false, 48), (1332, false, 118), (1336, false, 39), (1348, false, 118), (1349, false, 48), (1352, false, 9), (1353, false, 9), (1356, false, 118), (1357, false, 48), (1364, false, 70)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t2_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t2_sparse4)
    (cert := [(0, true, 71), (3, true, 28), (4, true, 166), (5, true, 20), (6, true, 171), (7, true, 48), (9, true, 82), (10, true, 8), (11, true, 28), (12, true, 28), (14, true, 22), (15, true, 20), (16, true, 3), (18, true, 28), (19, true, 20), (21, true, 16), (23, true, 20), (25, true, 55), (26, true, 158), (27, true, 20), (30, true, 20), (31, true, 16), (32, true, 3), (34, true, 16), (37, true, 22), (38, true, 28), (39, true, 84), (40, true, 554), (43, true, 84), (44, true, 3), (45, true, 22), (47, true, 22), (48, true, 22), (50, true, 26), (51, true, 4), (52, true, 48), (54, true, 3), (57, true, 126), (58, true, 3), (59, true, 28), (60, true, 56), (61, true, 194), (62, true, 56), (63, true, 56), (66, true, 166), (67, true, 3), (69, true, 50), (71, true, 3), (73, true, 126), (74, true, 3), (75, true, 22), (76, true, 6), (80, true, 174), (81, true, 69), (82, true, 48), (83, true, 3), (84, true, 246), (87, true, 123), (88, true, 110), (91, true, 123), (92, true, 123), (93, true, 123), (94, true, 7), (95, true, 13), (98, true, 103), (100, true, 20), (101, true, 222), (103, true, 213), (104, false, 582)])
    (bcert := [(1126, false, 123), (1134, false, 123), (1142, false, 123), (1158, false, 123), (1166, false, 123), (1190, false, 123), (1198, false, 123), (1206, false, 13), (1222, false, 123), (1230, false, 123), (1252, false, 123), (1253, false, 123), (1256, false, 123), (1260, false, 123), (1261, false, 123), (1268, false, 123), (1272, false, 103), (1284, false, 123), (1285, false, 103), (1288, false, 20), (1292, false, 123), (1293, false, 103), (1316, false, 123), (1317, false, 123), (1320, false, 20), (1324, false, 123), (1325, false, 123), (1332, false, 13), (1348, false, 123), (1349, false, 103), (1352, false, 20), (1356, false, 123), (1357, false, 103)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 2 ++ [⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t2_sparse4)
    (cert := [(0, true, 22), (2, true, 10), (3, true, 10), (4, true, 22), (6, true, 20), (7, true, 20), (8, true, 12), (14, true, 10), (21, true, 2), (25, true, 20), (26, true, 20), (31, true, 2), (34, true, 2), (37, true, 10), (39, true, 20), (41, true, 22), (42, true, 20), (45, true, 10), (47, true, 12), (48, true, 10), (50, true, 10), (52, true, 20), (53, true, 2), (55, true, 2), (60, true, 22), (61, true, 20), (62, true, 20), (68, true, 2), (69, true, 10), (70, true, 2), (72, true, 2), (77, true, 5), (79, true, 5), (80, true, 22), (81, true, 12), (82, true, 10), (84, true, 4), (85, true, 2), (86, true, 2), (87, true, 2), (89, true, 2), (90, true, 2), (91, true, 2), (92, true, 2), (93, true, 2), (96, true, 2), (101, true, 42), (103, true, 40), (104, true, 22)])
    (bcert := [(1126, false, 2), (1134, false, 2), (1142, false, 2), (1158, false, 2), (1166, false, 2), (1190, false, 2), (1198, false, 2), (1206, false, 2), (1222, false, 2), (1230, false, 2), (1252, false, 2), (1253, false, 2), (1256, false, 2), (1257, false, 2), (1260, false, 2), (1268, false, 2), (1272, false, 2), (1284, false, 2), (1285, false, 2), (1288, false, 2), (1289, false, 2), (1300, false, 2), (1304, false, 2), (1316, false, 2), (1324, false, 2), (1332, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

