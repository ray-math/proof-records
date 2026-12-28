import ProofLab.Erdos1011N41S8L5R125J37T2Sparse22

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf44 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse22)
    (cert := [(0, true, 11), (1, true, 7), (2, true, 10), (4, true, 18), (5, true, 39), (6, true, 10), (9, true, 3), (10, true, 3), (12, true, 3), (15, true, 29), (17, true, 39), (18, true, 10), (19, true, 11), (20, true, 11), (21, true, 10), (22, true, 10), (24, true, 3), (25, true, 13), (28, true, 3), (29, true, 6), (30, true, 7), (36, true, 10), (37, true, 1), (38, true, 10), (39, true, 3), (40, true, 5), (41, true, 8), (44, true, 21), (45, true, 18), (46, true, 18), (47, true, 6), (50, true, 6), (52, true, 3), (55, true, 11), (58, true, 3), (59, true, 2), (60, true, 21), (61, true, 21), (62, true, 10), (63, true, 22), (64, true, 11), (66, true, 11), (67, true, 11), (68, true, 11), (69, true, 11), (72, true, 49), (73, false, 40), (74, true, 10), (75, true, 10), (76, true, 57)])
    (bcert := [(1126, false, 11), (1134, false, 11), (1142, false, 11), (1158, false, 11), (1166, false, 11), (1190, false, 11), (1198, false, 11), (1206, false, 11), (1222, false, 11), (1230, false, 11), (1252, false, 11), (1253, false, 11), (1256, false, 11), (1257, false, 11), (1260, false, 11), (1261, false, 11), (1268, false, 11), (1284, false, 11), (1285, false, 11), (1288, false, 11), (1289, false, 11), (1292, false, 11), (1293, false, 11), (1316, false, 11), (1317, false, 11), (1320, false, 11), (1321, false, 11), (1324, false, 11), (1325, false, 11), (1332, false, 11), (1348, false, 11), (1349, false, 11), (1352, false, 11), (1353, false, 11), (1356, false, 11), (1357, false, 11)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse22_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf45 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse22)
    (cert := [(0, true, 110), (3, true, 110), (4, true, 64), (5, true, 152), (6, true, 110), (7, true, 172), (8, true, 44), (9, true, 88), (10, true, 88), (11, true, 26), (12, true, 88), (13, true, 22), (14, true, 22), (16, true, 110), (17, true, 110), (18, true, 152), (23, true, 26), (24, true, 88), (25, true, 152), (26, true, 90), (27, true, 544), (30, true, 242), (31, true, 12), (32, true, 14), (33, true, 26), (34, true, 26), (35, true, 110), (36, true, 70), (38, true, 42), (39, true, 88), (40, true, 22), (42, true, 220), (43, true, 198), (48, true, 176), (49, true, 22), (51, true, 218), (52, true, 42), (53, true, 72), (54, true, 42), (56, true, 11), (57, true, 26), (58, true, 40), (60, true, 126), (61, true, 110), (62, true, 110), (63, true, 84), (64, true, 42), (65, true, 42), (66, true, 42), (67, true, 42), (68, true, 42), (70, true, 42), (72, true, 262), (73, true, 110), (74, false, 632), (75, false, 220)])
    (bcert := [(1126, false, 42), (1134, false, 42), (1142, false, 42), (1158, false, 42), (1166, false, 42), (1190, false, 42), (1198, false, 42), (1222, false, 42), (1230, false, 42), (1252, false, 42), (1253, false, 42), (1256, false, 42), (1260, false, 42), (1261, false, 42), (1268, false, 42), (1272, false, 42), (1284, false, 42), (1285, false, 42), (1292, false, 42), (1293, false, 42), (1316, false, 42), (1317, false, 42), (1324, false, 42), (1325, false, 42), (1348, false, 42), (1349, false, 42), (1356, false, 42), (1357, false, 42)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse22_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
