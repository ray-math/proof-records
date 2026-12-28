import ProofLab.Erdos1011N41S8L5R63J37T3Sparse41

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf82 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse41)
    (cert := [(0, true, 16), (2, true, 6), (3, true, 16), (4, true, 2), (5, true, 12), (6, true, 3), (7, true, 10), (9, true, 2), (10, true, 2), (11, true, 4), (13, true, 5), (14, true, 5), (15, true, 5), (16, true, 10), (17, true, 2), (19, true, 50), (20, true, 6), (21, true, 16), (22, true, 38), (24, true, 2), (25, true, 8), (26, true, 16), (27, true, 10), (29, true, 2), (30, true, 2), (32, true, 2), (34, true, 58), (35, true, 46), (36, true, 11), (37, true, 4), (38, true, 10), (40, true, 15), (41, true, 4), (42, true, 10), (43, true, 9), (44, true, 6), (45, true, 10), (46, true, 10), (47, true, 2), (48, true, 8), (49, true, 20), (50, true, 2), (51, true, 9), (52, true, 2), (55, true, 2), (56, true, 5), (58, true, 5), (60, true, 16), (61, true, 18), (62, true, 10), (63, true, 4), (64, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 4), (71, true, 2), (72, true, 4), (73, true, 2), (75, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (82, true, 2), (83, true, 58), (84, false, 46), (85, true, 50), (86, true, 16), (88, false, 4), (89, true, 16), (90, true, 3), (91, true, 1), (92, false, 43)])
    (bcert := [(1189, false, 4), (1190, false, 4), (1192, false, 4), (1193, false, 2), (1196, false, 4), (1198, false, 4), (1204, false, 4), (1206, false, 4), (1208, false, 2), (1220, false, 4), (1221, false, 2), (1222, false, 2), (1224, false, 4), (1225, false, 2), (1236, false, 2), (1240, false, 2), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1257, false, 2), (1260, false, 2), (1268, false, 2), (1272, false, 2), (1284, false, 2), (1285, false, 2), (1288, false, 2), (1289, false, 2), (1300, false, 2), (1304, false, 2), (1316, false, 2), (1318, false, 2), (1320, false, 2), (1348, false, 2), (1352, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse41_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf83 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse41)
    (cert := [(0, true, 14), (1, true, 8), (2, true, 6), (3, true, 18), (4, true, 6), (5, true, 10), (6, true, 2), (7, true, 6), (8, true, 4), (12, true, 12), (16, true, 6), (18, true, 4), (19, true, 48), (20, true, 10), (21, true, 10), (23, true, 10), (25, true, 60), (26, true, 54), (28, true, 6), (31, true, 50), (33, true, 8), (34, true, 52), (35, true, 38), (36, true, 6), (38, true, 6), (39, true, 6), (43, true, 6), (46, true, 6), (47, true, 4), (48, true, 2), (49, true, 12), (53, true, 4), (54, true, 8), (57, true, 4), (59, true, 3), (60, true, 18), (61, true, 14), (62, true, 6), (63, true, 8), (65, true, 4), (69, true, 8), (74, true, 4), (75, true, 8), (76, true, 4), (77, true, 4), (78, true, 4), (79, true, 4), (81, true, 4), (83, true, 52), (84, false, 38), (85, true, 48), (86, true, 10), (88, false, 8), (89, true, 54), (90, true, 60), (91, true, 10), (92, true, 10), (93, false, 50)])
    (bcert := [(1189, false, 8), (1190, false, 8), (1192, false, 8), (1193, false, 4), (1196, false, 8), (1197, false, 4), (1198, false, 8), (1204, false, 8), (1206, false, 8), (1208, false, 4), (1220, false, 8), (1221, false, 8), (1222, false, 4), (1224, false, 4), (1225, false, 4), (1228, false, 4), (1229, false, 4), (1230, false, 4), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1262, false, 4), (1268, false, 4), (1272, false, 4), (1284, false, 4), (1285, false, 4), (1316, false, 4), (1317, false, 4), (1318, false, 4), (1320, false, 4), (1324, false, 4), (1326, false, 4), (1348, false, 4), (1349, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse41_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
