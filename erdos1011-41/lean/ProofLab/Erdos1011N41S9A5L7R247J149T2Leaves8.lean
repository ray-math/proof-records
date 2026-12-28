import ProofLab.Erdos1011N41S9A5L7R247J149T2Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t2_sparse8)
    (cert := [(0, true, 8), (1, true, 7), (2, true, 2), (3, true, 10), (4, true, 7), (5, true, 8), (6, true, 3), (7, true, 2), (8, true, 3), (9, true, 3), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 6), (14, true, 6), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 8), (19, true, 8), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 6), (24, true, 3), (25, true, 6), (26, true, 4), (27, true, 5), (28, true, 3), (29, true, 2), (30, true, 3), (31, true, 2), (32, true, 7), (33, true, 6), (34, true, 3), (35, true, 3), (36, true, 3), (37, true, 3), (38, true, 6), (39, true, 6), (40, true, 2), (41, true, 6), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 3), (46, true, 8), (47, true, 8), (48, true, 10), (49, true, 10), (50, true, 6), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 6), (64, true, 6), (67, true, 16), (69, true, 5), (70, true, 6), (71, true, 12)])
    (bcert := [(1380, false, 2), (1381, false, 2), (1382, false, 2), (1384, false, 2), (1396, false, 2), (1398, false, 2), (1400, false, 2), (1412, false, 2), (1413, false, 2), (1414, false, 2), (1416, false, 2), (1444, false, 2), (1446, false, 2), (1508, false, 2), (1510, false, 2), (1512, false, 2), (1524, false, 2), (1526, false, 2), (1528, false, 2), (1540, false, 2), (1542, false, 2), (1544, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
