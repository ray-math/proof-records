import ProofLab.Erdos1011N41S8L5R127J37T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse7)
    (cert := [(0, true, 48), (1, true, 48), (2, true, 19), (3, true, 45), (4, true, 19), (5, true, 33), (7, true, 2), (8, true, 2), (9, true, 8), (10, true, 1), (11, true, 9), (12, true, 19), (13, true, 10), (14, true, 9), (15, true, 48), (16, true, 57), (17, true, 266), (18, true, 1), (19, true, 37), (20, true, 137), (21, true, 9), (22, true, 9), (24, true, 11), (25, true, 8), (26, true, 1), (27, true, 9), (28, true, 38), (29, true, 38), (30, true, 38), (31, true, 10), (32, true, 12), (33, true, 2), (34, true, 12), (35, true, 12), (37, true, 169), (40, true, 12), (41, true, 29), (42, true, 2), (44, true, 2), (46, true, 6), (47, true, 8), (49, true, 2), (53, true, 29), (55, true, 31), (57, true, 12), (58, true, 12), (59, true, 2), (62, true, 12), (63, true, 12), (64, true, 12), (65, true, 12), (66, true, 29), (68, true, 2), (70, true, 2), (71, true, 14), (73, true, 2), (75, true, 29), (76, true, 29), (77, true, 31), (79, true, 2), (80, true, 4), (82, true, 46), (83, true, 57), (84, true, 10), (85, true, 29), (86, true, 9), (109, true, 9), (110, true, 9), (111, true, 105), (112, false, 137), (113, true, 10), (115, false, 29), (116, false, 266), (117, false, 181)])
    (bcert := [(1252, false, 9), (1253, false, 9), (1254, false, 9), (1256, false, 9), (1260, false, 9), (1261, false, 9), (1262, false, 9), (1268, false, 9), (1270, false, 9), (1284, false, 9), (1288, false, 9), (1292, false, 9), (1316, false, 9), (1317, false, 9), (1318, false, 9), (1320, false, 9), (1324, false, 9), (1325, false, 9), (1326, false, 9), (1332, false, 9), (1334, false, 9), (1348, false, 9), (1352, false, 9), (1356, false, 9)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse7)
    (cert := [(0, true, 254), (1, true, 276), (2, true, 84), (4, true, 1262), (6, true, 68), (7, true, 64), (8, true, 126), (9, true, 62), (10, true, 62), (12, true, 28), (13, true, 62), (14, true, 22), (15, true, 276), (16, true, 276), (17, true, 1948), (19, true, 192), (20, true, 3306), (21, true, 124), (23, true, 102), (24, true, 204), (26, true, 124), (28, true, 90), (29, true, 90), (30, true, 192), (31, true, 126), (32, true, 80), (33, true, 126), (34, true, 80), (36, true, 34), (38, true, 1202), (39, true, 34), (42, true, 126), (43, true, 64), (45, true, 126), (47, true, 252), (48, true, 64), (50, true, 204), (51, true, 64), (52, true, 1076), (54, true, 90), (56, true, 80), (57, true, 80), (58, true, 34), (59, true, 62), (60, true, 40), (61, true, 34), (63, true, 34), (64, true, 34), (65, true, 34), (66, true, 128), (67, true, 64), (68, true, 204), (69, true, 64), (70, true, 182), (71, true, 330), (72, true, 64), (73, true, 158), (74, true, 64), (75, true, 90), (76, true, 90), (77, true, 162), (78, true, 17), (81, true, 46), (82, true, 26), (83, true, 174), (84, true, 62), (86, true, 64), (87, true, 64), (88, true, 64), (89, true, 124), (90, true, 64), (91, true, 90), (92, true, 22), (93, true, 128), (94, true, 64), (95, true, 124), (96, true, 64), (97, true, 102), (98, true, 124), (99, true, 64), (100, true, 124), (101, true, 64), (102, true, 90), (103, true, 90), (104, true, 128), (105, true, 26), (106, true, 64), (107, true, 64), (108, true, 38), (110, true, 22), (111, true, 552), (112, false, 3306), (113, true, 126), (115, false, 1076), (116, false, 1948), (117, true, 1122)])
    (bcert := [(1252, false, 64), (1253, false, 64), (1254, false, 64), (1256, false, 64), (1257, false, 42), (1260, false, 64), (1262, false, 64), (1268, false, 64), (1284, false, 64), (1285, false, 4), (1288, false, 26), (1289, false, 4), (1300, false, 38), (1316, false, 64), (1318, false, 64), (1324, false, 64), (1326, false, 64)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
