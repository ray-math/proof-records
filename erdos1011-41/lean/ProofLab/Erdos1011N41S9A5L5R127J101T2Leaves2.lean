import ProofLab.Erdos1011N41S9A5L5R127J101T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse2)
    (cert := [(1, true, 1), (2, true, 5), (3, true, 5), (6, true, 4), (7, true, 5), (8, true, 5), (9, true, 5), (11, true, 5), (15, true, 1), (17, true, 5), (18, true, 5), (20, true, 5), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 5), (28, true, 5), (29, true, 5), (30, true, 5), (32, true, 15), (34, true, 4), (36, true, 1), (38, true, 43), (40, true, 1), (42, true, 1), (43, true, 1), (45, true, 11), (47, true, 6), (48, true, 6), (49, true, 3), (50, true, 1), (51, true, 1), (52, true, 6), (53, true, 8), (54, true, 6), (55, true, 11), (57, true, 5), (59, true, 15), (60, true, 5), (61, true, 5), (63, true, 1), (64, true, 1), (65, true, 4), (66, true, 4), (67, true, 3), (71, true, 1), (72, true, 1), (74, true, 11), (78, true, 1), (80, true, 2), (81, true, 9), (83, true, 11), (86, true, 1), (87, true, 4), (88, true, 4), (91, true, 5), (92, true, 5), (93, true, 5), (111, false, 20), (112, false, 11), (113, true, 5), (114, true, 5), (115, true, 4), (116, false, 43)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse2)
    (cert := [(0, true, 116), (4, true, 46), (5, true, 116), (7, true, 46), (8, true, 46), (9, true, 46), (10, true, 8), (12, true, 70), (13, true, 24), (14, true, 46), (16, true, 70), (17, true, 38), (18, true, 38), (19, true, 30), (20, true, 38), (21, true, 22), (22, true, 8), (27, true, 116), (28, true, 38), (29, true, 116), (30, true, 38), (31, true, 30), (32, true, 1132), (33, true, 100), (34, true, 164), (35, true, 94), (37, true, 70), (39, true, 116), (41, true, 70), (44, true, 46), (46, true, 70), (47, true, 12), (48, true, 72), (51, true, 78), (53, true, 6), (56, true, 36), (58, true, 40), (59, true, 154), (61, true, 146), (62, true, 70), (66, true, 46), (68, true, 70), (69, true, 70), (70, true, 70), (73, true, 46), (75, true, 70), (76, true, 70), (77, true, 70), (79, true, 46), (82, true, 46), (84, true, 70), (85, true, 15), (87, true, 8), (88, true, 116), (89, true, 116), (90, true, 116), (91, true, 116), (92, true, 116), (94, true, 70), (95, true, 70), (96, true, 70), (97, true, 70), (98, true, 70), (99, true, 70), (100, true, 70), (101, true, 70), (102, true, 70), (103, true, 70), (104, true, 70), (105, true, 70), (106, true, 70), (107, true, 70), (108, true, 70), (109, true, 70), (110, true, 70), (111, false, 1170), (112, false, 46), (113, true, 116), (114, true, 116), (115, true, 164), (116, true, 116), (117, false, 94)])
    (bcert := [(1252, false, 70), (1253, false, 70), (1254, false, 70), (1256, false, 70), (1257, false, 70), (1260, false, 70), (1261, false, 70), (1262, false, 70), (1268, false, 70), (1270, false, 70), (1284, false, 70), (1285, false, 70), (1286, false, 70), (1288, false, 70), (1289, false, 70), (1292, false, 70), (1293, false, 70), (1294, false, 70), (1316, false, 70), (1317, false, 70), (1318, false, 70), (1320, false, 70), (1321, false, 70), (1324, false, 70), (1325, false, 70), (1326, false, 70), (1348, false, 70), (1349, false, 70), (1350, false, 70), (1352, false, 70), (1353, false, 70), (1356, false, 70), (1357, false, 70), (1358, false, 70)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
