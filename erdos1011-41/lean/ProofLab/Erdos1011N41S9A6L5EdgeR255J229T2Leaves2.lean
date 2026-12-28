import ProofLab.Erdos1011N41S9A6L5EdgeR255J229T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R255J229t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(396, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R255J229t2_sparse2)
    (cert := [(0, true, 44), (1, true, 44), (2, true, 42), (3, true, 42), (4, true, 46), (5, true, 46), (6, true, 44), (7, true, 46), (8, true, 44), (9, true, 44), (10, true, 44), (11, true, 44), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (24, true, 2), (25, true, 2), (28, true, 2), (29, true, 2), (30, true, 44), (31, true, 43), (32, true, 43), (33, true, 43), (34, true, 42), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 42), (48, true, 42), (49, true, 35), (50, true, 8), (51, true, 20), (52, true, 23), (53, true, 42), (54, true, 21), (55, true, 46), (56, true, 46), (57, true, 46), (58, true, 44), (59, true, 44), (60, true, 44), (61, true, 42), (62, true, 1), (63, true, 1), (64, true, 1), (65, true, 1), (66, true, 1), (67, true, 1), (68, true, 1), (69, true, 1), (70, true, 1), (71, true, 1), (72, true, 1), (73, true, 1), (74, true, 1), (75, true, 1), (76, true, 1), (77, true, 1), (78, true, 1), (79, true, 1), (80, true, 1), (81, true, 2), (82, true, 43), (89, true, 42)])
    (bcert := [(102, false, 42), (108, false, 42), (110, false, 40), (116, false, 42), (118, false, 40), (358, false, 40), (364, false, 41), (366, false, 126), (372, false, 41), (374, false, 126), (1380, false, 1), (1381, false, 1), (1382, false, 1), (1384, false, 1), (1388, false, 1), (1396, false, 1), (1400, false, 1), (1412, false, 1), (1413, false, 1), (1414, false, 1), (1444, false, 1), (1445, false, 1), (1446, false, 1), (1476, false, 1), (1477, false, 1), (1478, false, 1), (1508, false, 1), (1509, false, 1), (1510, false, 1), (1540, false, 1), (1541, false, 1), (1542, false, 1), (1572, false, 1), (1573, false, 1), (1574, false, 1), (1604, false, 1), (1605, false, 1), (1606, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R255J229t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R255J229t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 255 229 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R255J229t2_sparse2)
    (cert := [(7, true, 1), (23, true, 1), (26, true, 1), (27, true, 1), (84, false, 1), (88, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R255J229t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
