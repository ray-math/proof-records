import ProofLab.Erdos1011N41S9A5L5R253J101T2Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(492, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(488, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(492, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(488, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t2_sparse9)
    (cert := [(0, true, 192), (1, true, 108), (2, true, 28), (3, true, 88), (4, true, 39), (5, true, 247), (6, true, 192), (7, true, 104), (8, true, 51), (9, true, 51), (10, true, 51), (11, true, 41), (12, true, 14), (13, true, 41), (14, true, 41), (15, true, 14), (16, true, 14), (17, true, 41), (18, true, 8), (19, true, 33), (20, true, 41), (21, true, 41), (22, true, 14), (23, true, 14), (28, true, 41), (29, true, 41), (30, true, 14), (31, true, 14), (32, true, 41), (33, true, 41), (34, true, 200), (35, true, 51), (36, true, 47), (37, true, 196), (38, true, 51), (39, true, 102), (40, true, 141), (41, true, 192), (42, true, 192), (43, true, 55), (44, true, 192), (45, true, 55), (46, true, 192), (47, true, 1), (48, true, 54), (49, true, 51), (50, true, 182), (51, true, 61), (52, true, 206), (53, true, 192), (54, true, 205), (55, true, 19), (56, true, 102), (57, true, 102), (58, true, 14), (59, true, 14), (60, true, 55), (61, true, 14), (62, true, 14), (63, true, 55), (64, true, 14), (65, true, 51), (66, true, 45), (67, true, 247), (68, true, 247), (69, true, 192), (70, true, 192), (71, true, 247), (72, true, 192), (73, true, 110), (74, true, 55), (75, true, 55), (76, true, 55), (77, true, 14), (78, true, 14), (79, true, 55), (80, true, 14), (81, true, 14), (82, true, 55), (83, true, 14), (84, true, 55), (85, true, 55), (86, true, 41), (87, true, 14), (91, true, 192), (92, true, 224), (93, false, 41), (94, false, 41), (95, true, 200), (96, true, 398), (97, true, 384)])
    (bcert := [(1126, false, 55), (1134, false, 55), (1142, false, 55), (1158, false, 55), (1166, false, 55), (1190, false, 55), (1198, false, 55), (1222, false, 55), (1230, false, 55), (1254, false, 55), (1262, false, 55), (1270, false, 55), (1286, false, 41), (1294, false, 41), (1318, false, 41), (1326, false, 41), (1350, false, 41), (1358, false, 41), (1380, false, 55), (1381, false, 55), (1384, false, 55), (1388, false, 55), (1389, false, 55), (1396, false, 55), (1400, false, 55), (1412, false, 55), (1413, false, 55), (1420, false, 55), (1421, false, 55), (1444, false, 55), (1445, false, 55), (1452, false, 55), (1453, false, 55), (1476, false, 55), (1477, false, 55), (1484, false, 55), (1485, false, 55), (1508, false, 55), (1509, false, 41), (1512, false, 55), (1516, false, 55), (1517, false, 41), (1524, false, 55), (1528, false, 55), (1540, false, 41), (1541, false, 41), (1548, false, 41), (1549, false, 41), (1572, false, 41), (1573, false, 41), (1580, false, 41), (1581, false, 41), (1604, false, 41), (1605, false, 41), (1612, false, 41)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R253J101t2_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(492, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(492, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R253J101t2_sparse9)
    (cert := [(24, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (93, false, 1), (94, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R253J101t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
