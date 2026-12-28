import ProofLab.Erdos1011N41S8L5R63J37T3Sparse46

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf92 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse46)
    (cert := [(0, true, 87), (1, true, 169), (2, true, 31), (3, true, 193), (5, true, 137), (6, true, 20), (7, true, 137), (8, true, 13), (9, true, 334), (11, true, 11), (12, true, 106), (13, true, 31), (14, true, 25), (15, true, 21), (16, true, 53), (17, true, 21), (18, true, 21), (20, true, 53), (21, true, 95), (23, true, 56), (25, true, 3), (30, true, 928), (31, true, 21), (32, true, 87), (33, true, 21), (34, true, 865), (35, true, 56), (36, true, 358), (37, true, 42), (39, true, 271), (43, true, 53), (44, true, 56), (45, true, 914), (46, true, 830), (48, true, 63), (49, true, 95), (50, true, 63), (51, true, 42), (52, true, 116), (53, true, 98), (54, true, 53), (55, true, 95), (56, true, 3), (57, true, 11), (58, true, 31), (59, true, 137), (60, true, 3), (61, true, 77), (62, true, 3), (63, true, 53), (64, true, 56), (65, true, 74), (66, true, 21), (67, true, 87), (68, true, 193), (69, true, 31), (71, true, 53), (72, true, 53), (73, true, 53), (74, true, 53), (75, true, 56), (76, true, 3), (77, true, 56), (78, true, 53), (79, true, 56), (80, true, 53), (81, true, 53), (82, true, 56), (83, true, 53), (84, true, 53), (85, true, 3), (86, true, 53), (87, true, 3), (88, true, 56), (89, true, 3), (90, true, 53), (91, true, 56), (92, true, 53), (93, true, 53), (94, true, 3), (95, true, 53), (96, true, 53), (97, true, 914), (98, false, 830), (99, true, 928), (100, true, 87), (103, true, 358), (105, false, 886), (106, false, 271)])
    (bcert := [(1188, false, 53), (1189, false, 53), (1190, false, 53), (1192, false, 53), (1196, false, 53), (1197, false, 50), (1198, false, 53), (1204, false, 53), (1206, false, 53), (1220, false, 53), (1222, false, 50), (1224, false, 53), (1228, false, 50), (1230, false, 50), (1252, false, 53), (1253, false, 53), (1254, false, 53), (1256, false, 53), (1260, false, 53), (1261, false, 53), (1262, false, 53), (1268, false, 53), (1272, false, 53), (1284, false, 53), (1288, false, 53), (1300, false, 53), (1304, false, 53), (1316, false, 53), (1317, false, 53), (1318, false, 50), (1324, false, 50), (1325, false, 50), (1326, false, 50)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse46_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf93 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse46)
    (cert := [(0, true, 14), (1, true, 2), (2, true, 8), (3, true, 14), (4, true, 5), (5, true, 8), (10, true, 3), (13, true, 3), (14, true, 3), (15, true, 4), (17, true, 4), (18, true, 4), (19, true, 6), (21, true, 8), (22, true, 18), (24, true, 6), (26, true, 6), (27, true, 2), (28, true, 1), (29, true, 3), (30, true, 60), (31, true, 4), (32, true, 6), (33, true, 4), (34, true, 64), (35, true, 6), (38, true, 8), (40, true, 26), (41, true, 4), (42, true, 14), (44, true, 6), (45, true, 54), (46, true, 46), (47, true, 8), (48, true, 4), (49, true, 8), (50, true, 12), (51, true, 8), (52, true, 18), (53, true, 14), (54, true, 6), (55, true, 8), (58, true, 8), (59, true, 16), (61, true, 4), (63, true, 6), (64, true, 6), (65, true, 10), (66, true, 4), (67, true, 14), (68, true, 14), (69, true, 8), (70, true, 6), (97, true, 54), (98, false, 46), (99, true, 60), (100, true, 6), (105, false, 68), (106, true, 44), (108, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse46_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
