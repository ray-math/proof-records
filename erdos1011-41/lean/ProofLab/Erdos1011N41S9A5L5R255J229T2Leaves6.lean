import ProofLab.Erdos1011N41S9A5L5R255J229T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J229t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 229 2 ++ [⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J229t2_sparse6)
    (cert := [(0, true, 410), (1, true, 340), (2, true, 216), (3, true, 216), (4, true, 70), (5, true, 70), (6, true, 70), (7, true, 50), (8, true, 20), (9, true, 70), (10, true, 70), (11, true, 70), (12, true, 30), (13, true, 40), (14, true, 70), (15, true, 70), (16, true, 70), (17, true, 70), (18, true, 70), (19, true, 10), (20, true, 60), (21, true, 70), (22, true, 70), (23, true, 70), (24, true, 70), (25, true, 162), (26, true, 70), (27, true, 10), (28, true, 60), (29, true, 10), (30, true, 60), (31, true, 340), (32, true, 340), (33, true, 340), (34, true, 270), (35, true, 378), (36, true, 378), (37, true, 194), (38, true, 102), (39, true, 32), (40, true, 340), (41, true, 124), (42, true, 270), (43, true, 10), (44, true, 60), (45, true, 70), (46, true, 108), (47, true, 54), (48, true, 70), (49, true, 70), (50, true, 162), (51, true, 70), (52, true, 162), (53, true, 70), (54, true, 54), (55, true, 108), (56, true, 162), (57, true, 108), (58, true, 27), (59, true, 410), (60, true, 410), (61, true, 410), (62, true, 480), (63, true, 480), (64, true, 480), (65, true, 480), (66, true, 318), (67, true, 480), (68, true, 270), (69, true, 70), (70, true, 70), (71, true, 70), (72, true, 70), (73, true, 70), (74, true, 70), (75, true, 70), (76, true, 70), (77, true, 70), (78, true, 70), (79, true, 270), (80, true, 1020), (81, true, 270)])
    (bcert := [(102, false, 108), (108, false, 108), (116, false, 108), (366, false, 158), (372, false, 38), (374, false, 362), (1380, false, 70), (1381, false, 70), (1382, false, 70), (1384, false, 70), (1388, false, 70), (1390, false, 70), (1396, false, 70), (1398, false, 70), (1412, false, 70), (1414, false, 70), (1416, false, 70), (1444, false, 70), (1446, false, 70), (1448, false, 70), (1476, false, 70), (1478, false, 70), (1480, false, 70), (1508, false, 70), (1510, false, 70), (1512, false, 70), (1540, false, 70), (1542, false, 70), (1544, false, 70), (1572, false, 70), (1574, false, 70), (1576, false, 70), (1604, false, 70), (1606, false, 70), (1608, false, 70)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J229t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
