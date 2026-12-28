import ProofLab.Erdos1011N41S9A5L5R127J101T2Sparse28

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf56 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(329, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(329, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse28)
    (cert := [(0, true, 30), (1, true, 14), (2, true, 2), (3, true, 16), (5, true, 30), (6, true, 22), (7, true, 26), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 26), (15, true, 26), (16, true, 26), (17, true, 26), (18, true, 90), (21, true, 30), (22, true, 34), (24, true, 26), (26, true, 34), (27, true, 26), (28, true, 4), (29, true, 26), (31, true, 4), (32, true, 8), (33, true, 4), (34, true, 30), (35, true, 30), (36, true, 30), (37, true, 4), (38, true, 30), (40, true, 4), (41, true, 4), (42, true, 4), (43, true, 4), (44, true, 4), (45, true, 2), (46, true, 2), (47, true, 4), (48, true, 30), (50, true, 4), (51, true, 4), (52, true, 4), (53, true, 4), (54, true, 4), (55, true, 4), (56, true, 26), (58, true, 20), (59, true, 10), (60, true, 4), (61, true, 4), (62, true, 13), (63, true, 34), (64, true, 32), (65, true, 30), (66, true, 30), (67, true, 34), (68, true, 26), (69, true, 8), (70, true, 4), (71, true, 4), (72, true, 4), (73, true, 4), (74, true, 4), (75, true, 4), (76, true, 4), (77, true, 4), (78, true, 4), (79, true, 4), (80, true, 4), (81, true, 4), (82, true, 4), (83, true, 4), (84, true, 4), (85, true, 4), (86, true, 4), (87, true, 4), (88, true, 4), (89, true, 4), (90, true, 4), (91, true, 4), (92, true, 4), (93, true, 4), (94, true, 4), (96, true, 34), (97, true, 42), (98, true, 34), (99, true, 64), (100, true, 78), (101, true, 26), (103, false, 90)])
    (bcert := [(1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1262, false, 4), (1268, false, 4), (1270, false, 4), (1272, false, 4), (1284, false, 4), (1285, false, 4), (1286, false, 4), (1316, false, 4), (1317, false, 4), (1318, false, 4), (1348, false, 4), (1349, false, 4), (1350, false, 4), (1380, false, 4), (1381, false, 4), (1382, false, 4), (1384, false, 4), (1388, false, 4), (1390, false, 4), (1396, false, 4), (1398, false, 4), (1400, false, 4), (1412, false, 4), (1413, false, 4), (1414, false, 4), (1444, false, 4), (1445, false, 4), (1446, false, 4), (1476, false, 4), (1477, false, 4), (1478, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse28_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf57 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(329, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(329, (1 : Int))], none, some (0 : Int)⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse28)
    (cert := [(0, true, 2), (1, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (19, true, 2), (20, true, 4), (21, true, 2), (22, true, 2), (23, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (30, true, 2), (33, true, 2), (35, true, 2), (39, true, 2), (49, true, 2), (57, true, 2), (58, true, 2), (62, true, 1), (63, true, 2), (64, true, 2), (65, true, 2), (67, true, 2), (68, true, 2), (96, true, 2), (97, true, 2), (99, true, 6), (100, true, 6), (101, true, 2), (103, true, 2), (104, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse28_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
