import ProofLab.Erdos1011N41S8L5R63J37T3Sparse59

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf118 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse59)
    (cert := [(0, true, 120), (1, true, 155), (2, true, 60), (3, true, 135), (4, true, 80), (6, true, 40), (7, true, 15), (9, true, 28), (10, true, 28), (12, true, 28), (13, true, 20), (14, true, 10), (15, true, 20), (17, true, 100), (18, true, 20), (20, true, 30), (21, true, 20), (23, true, 5), (24, true, 35), (26, true, 10), (27, true, 84), (28, true, 105), (29, true, 28), (31, true, 204), (32, true, 25), (33, true, 756), (34, true, 30), (35, true, 100), (36, true, 35), (37, true, 30), (38, true, 40), (39, true, 244), (40, true, 130), (41, true, 135), (42, true, 97), (43, true, 31), (44, true, 100), (45, true, 41), (46, true, 87), (48, true, 56), (49, true, 99), (52, true, 81), (53, true, 10), (54, true, 105), (55, true, 30), (56, true, 100), (57, true, 205), (58, true, 30), (59, true, 30), (60, true, 33), (61, true, 30), (62, true, 10), (63, true, 40), (64, true, 38), (65, true, 28), (66, true, 22), (67, true, 115), (68, true, 150), (69, true, 100), (71, true, 20), (72, true, 10), (73, true, 10), (74, true, 10), (75, true, 5), (76, true, 15), (77, true, 10), (78, true, 5), (79, true, 10), (80, true, 10), (81, true, 15), (82, true, 10), (83, true, 20), (84, true, 5), (85, true, 10), (86, true, 5), (87, true, 10), (88, true, 5), (89, true, 10), (90, true, 15), (91, true, 10), (92, true, 10), (93, true, 20), (94, true, 10), (95, true, 10), (96, true, 5), (97, true, 5), (98, true, 10), (99, true, 5), (100, true, 244), (101, true, 265), (102, true, 105), (103, false, 30), (104, true, 56), (105, false, 756), (106, true, 176), (107, false, 227)])
    (bcert := [(1188, false, 10), (1189, false, 10), (1190, false, 10), (1192, false, 10), (1193, false, 5), (1196, false, 10), (1197, false, 10), (1198, false, 10), (1204, false, 10), (1220, false, 10), (1224, false, 5), (1252, false, 10), (1253, false, 10), (1254, false, 10), (1256, false, 10), (1257, false, 5), (1260, false, 10), (1261, false, 5), (1262, false, 10), (1268, false, 10), (1284, false, 10), (1285, false, 5), (1288, false, 10), (1289, false, 5), (1316, false, 10), (1317, false, 5), (1318, false, 10), (1320, false, 5), (1324, false, 10), (1325, false, 5), (1326, false, 10), (1332, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse59_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf119 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse59)
    (cert := [(0, true, 40), (1, true, 40), (2, true, 27), (3, true, 32), (4, true, 5), (5, true, 27), (7, true, 3), (8, true, 5), (9, true, 1), (10, true, 1), (11, true, 8), (12, true, 1), (16, true, 8), (19, true, 8), (20, true, 8), (22, true, 8), (25, true, 8), (27, true, 30), (28, true, 32), (29, true, 1), (30, true, 8), (31, true, 40), (33, true, 229), (34, true, 8), (35, true, 32), (36, true, 8), (37, true, 8), (38, true, 8), (39, true, 40), (40, true, 32), (41, true, 32), (42, true, 31), (43, true, 2), (44, true, 32), (45, true, 29), (46, true, 4), (47, true, 8), (48, true, 2), (50, true, 39), (51, true, 2), (54, true, 32), (55, true, 8), (56, true, 32), (57, true, 64), (58, true, 8), (60, true, 9), (61, true, 8), (63, true, 8), (64, true, 1), (65, true, 1), (66, true, 15), (67, true, 40), (68, true, 40), (69, true, 32), (70, true, 8), (100, true, 40), (101, true, 64), (102, true, 32), (103, false, 8), (104, true, 29), (105, false, 229), (106, true, 39), (107, true, 6), (109, false, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse59_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
