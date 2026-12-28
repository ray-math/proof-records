import ProofLab.Erdos1011N41S8L5R63J37T2Sparse19

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse19)
    (cert := [(0, true, 14), (2, true, 18), (4, true, 15), (6, true, 7), (7, true, 2), (8, true, 3), (9, true, 3), (11, true, 3), (12, true, 1), (13, true, 3), (14, true, 3), (15, true, 5), (16, true, 3), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 48), (23, true, 3), (24, true, 91), (25, true, 3), (26, true, 3), (27, true, 48), (30, true, 7), (31, true, 3), (32, true, 3), (34, true, 3), (35, true, 9), (37, true, 7), (39, true, 7), (40, true, 7), (41, true, 3), (42, true, 9), (43, true, 3), (45, true, 13), (46, true, 15), (47, true, 15), (48, true, 18), (50, true, 6), (52, true, 9), (54, true, 6), (55, true, 11), (56, true, 3), (57, true, 13), (59, true, 9), (60, true, 19), (62, true, 10), (64, true, 11), (67, true, 11), (68, true, 17), (69, true, 3), (70, true, 11), (71, true, 18), (72, true, 3), (73, true, 15), (74, true, 7), (76, true, 7), (77, true, 7), (78, true, 7), (79, true, 4), (81, true, 11), (82, true, 4), (84, true, 4), (86, true, 4), (88, true, 11), (89, true, 11), (90, true, 11), (91, true, 4), (92, true, 11), (93, true, 11), (97, true, 4), (98, true, 39), (99, false, 48), (100, false, 9), (101, false, 91), (102, true, 3), (103, false, 3), (104, false, 51)])
    (bcert := [(1188, false, 11), (1189, false, 11), (1190, false, 11), (1192, false, 11), (1193, false, 7), (1196, false, 11), (1197, false, 11), (1198, false, 11), (1204, false, 11), (1206, false, 11), (1220, false, 11), (1221, false, 7), (1222, false, 11), (1224, false, 11), (1225, false, 7), (1228, false, 11), (1229, false, 7), (1230, false, 11), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1261, false, 4), (1262, false, 4), (1268, false, 4), (1270, false, 4), (1284, false, 4), (1286, false, 4), (1288, false, 4), (1292, false, 4), (1294, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse19_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse19)
    (cert := [(0, true, 30), (1, true, 102), (2, true, 40), (3, true, 8), (5, true, 22), (6, true, 18), (10, true, 4), (11, true, 8), (12, true, 6), (14, true, 18), (16, true, 4), (17, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 213), (23, true, 4), (24, true, 48), (25, true, 4), (26, true, 4), (28, true, 41), (29, true, 22), (31, true, 66), (32, true, 4), (33, true, 55), (34, true, 4), (35, true, 12), (36, true, 11), (38, true, 7), (41, true, 4), (42, true, 12), (43, true, 4), (44, true, 19), (46, true, 28), (47, true, 25), (48, true, 37), (49, true, 5), (50, true, 8), (51, true, 12), (53, true, 8), (55, true, 8), (56, true, 4), (57, true, 20), (58, true, 2), (59, true, 12), (60, true, 28), (61, true, 2), (62, true, 24), (63, true, 2), (65, true, 4), (66, true, 12), (68, true, 16), (69, true, 4), (70, true, 26), (71, true, 32), (72, true, 8), (73, true, 27), (75, true, 11), (77, true, 7), (79, true, 7), (80, true, 5), (81, true, 8), (82, true, 8), (83, true, 2), (84, true, 8), (85, true, 2), (86, true, 16), (87, true, 2), (88, true, 4), (89, true, 12), (90, true, 8), (91, true, 5), (92, true, 16), (93, true, 10), (94, true, 8), (95, true, 1), (96, true, 3), (97, true, 10), (98, true, 78), (99, false, 213), (100, false, 12), (101, false, 48), (102, true, 66), (103, false, 4), (104, true, 37), (105, false, 22), (106, false, 55)])
    (bcert := [(1188, false, 22), (1189, false, 22), (1190, false, 22), (1192, false, 22), (1193, false, 12), (1196, false, 22), (1197, false, 14), (1198, false, 22), (1204, false, 22), (1206, false, 22), (1208, false, 8), (1220, false, 22), (1221, false, 8), (1222, false, 14), (1224, false, 18), (1225, false, 8), (1228, false, 14), (1230, false, 14), (1236, false, 12), (1238, false, 4), (1240, false, 8), (1252, false, 11), (1253, false, 11), (1254, false, 11), (1256, false, 11), (1257, false, 1), (1260, false, 11), (1262, false, 11), (1268, false, 11), (1270, false, 11), (1284, false, 11), (1286, false, 3), (1288, false, 10), (1292, false, 3), (1294, false, 3), (1300, false, 1), (1316, false, 6), (1317, false, 3), (1318, false, 6), (1320, false, 3), (1324, false, 6), (1326, false, 6), (1332, false, 6), (1334, false, 6), (1348, false, 6), (1352, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse19_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
