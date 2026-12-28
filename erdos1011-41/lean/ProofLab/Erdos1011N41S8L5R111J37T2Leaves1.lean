import ProofLab.Erdos1011N41S8L5R111J37T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t2_sparse1)
    (cert := [(0, true, 13), (3, true, 2), (4, true, 9), (6, true, 4), (9, true, 3), (10, true, 1), (12, true, 2), (14, true, 4), (17, true, 2), (18, true, 4), (19, true, 3), (20, true, 2), (21, true, 4), (22, true, 36), (23, true, 5), (24, true, 9), (25, true, 9), (26, true, 9), (28, true, 4), (30, true, 2), (33, true, 2), (35, true, 6), (40, true, 4), (44, true, 1), (45, true, 4), (46, true, 4), (47, true, 2), (48, true, 6), (51, true, 6), (52, true, 8), (53, true, 5), (54, true, 13), (55, true, 11), (57, true, 2), (60, true, 5), (61, true, 2), (63, true, 2), (64, true, 13), (65, true, 13), (66, true, 4), (67, true, 14), (69, true, 5), (72, true, 5), (74, true, 9), (75, true, 5), (77, true, 5), (78, true, 4), (80, false, 36), (81, false, 4), (82, true, 39), (83, true, 4)])
    (bcert := [(1140, false, 5), (1142, false, 5), (1144, false, 5), (1172, false, 5), (1176, false, 5), (1204, false, 5), (1206, false, 5), (1208, false, 5), (1236, false, 5), (1240, false, 5), (1252, false, 9), (1253, false, 9), (1254, false, 9), (1256, false, 9), (1257, false, 9), (1260, false, 9), (1262, false, 9), (1284, false, 9), (1285, false, 9), (1286, false, 4), (1288, false, 9), (1289, false, 9), (1316, false, 9), (1317, false, 9), (1318, false, 9), (1320, false, 9), (1321, false, 9), (1324, false, 9), (1326, false, 9), (1348, false, 9), (1349, false, 9), (1350, false, 4), (1352, false, 9), (1353, false, 9)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t2_sparse1)
    (cert := [(0, true, 77), (1, true, 13), (2, true, 31), (4, true, 86), (5, true, 27), (6, true, 44), (7, true, 44), (8, true, 14), (9, true, 22), (10, true, 11), (11, true, 16), (12, true, 30), (13, true, 22), (14, true, 2), (15, true, 11), (16, true, 22), (17, true, 13), (20, true, 30), (22, true, 249), (23, true, 26), (24, true, 13), (25, true, 13), (26, true, 26), (27, true, 13), (29, true, 44), (30, true, 30), (31, true, 321), (32, true, 22), (33, true, 30), (34, true, 27), (36, true, 63), (37, true, 22), (38, true, 22), (39, true, 22), (41, true, 82), (42, true, 22), (43, true, 42), (46, true, 82), (47, true, 30), (48, true, 27), (49, true, 36), (50, true, 27), (52, true, 60), (56, true, 42), (58, true, 52), (59, true, 42), (60, true, 55), (61, true, 94), (62, true, 22), (63, true, 8), (64, true, 99), (65, true, 99), (66, true, 44), (67, true, 97), (68, true, 13), (69, true, 42), (70, true, 42), (71, true, 42), (72, true, 55), (73, true, 42), (74, true, 55), (75, true, 42), (76, true, 29), (77, true, 13), (79, true, 13), (80, false, 249), (81, true, 44), (82, false, 321)])
    (bcert := [(1140, false, 42), (1142, false, 42), (1144, false, 42), (1172, false, 42), (1176, false, 42), (1204, false, 42), (1206, false, 42), (1252, false, 55), (1253, false, 55), (1254, false, 55), (1256, false, 55), (1257, false, 55), (1260, false, 55), (1262, false, 55), (1284, false, 55), (1285, false, 55), (1286, false, 13), (1288, false, 55), (1289, false, 55), (1316, false, 55), (1317, false, 13), (1318, false, 55), (1320, false, 13), (1321, false, 13), (1324, false, 55), (1326, false, 55), (1348, false, 13), (1349, false, 13), (1352, false, 13), (1353, false, 13)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
