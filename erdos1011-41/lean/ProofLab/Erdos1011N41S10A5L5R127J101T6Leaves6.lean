import ProofLab.Erdos1011N41S10A5L5R127J101T6Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1477, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1445, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1449, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1492, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1545, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1513, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1481, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1560, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1477, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1445, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1449, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1492, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1545, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1513, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1481, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1560, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse6)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (5, true, 6), (6, true, 6), (7, true, 3), (8, true, 6), (9, true, 6), (10, true, 2), (11, true, 2), (12, true, 4), (14, true, 3), (15, true, 3), (17, true, 3), (18, true, 4), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 6), (31, true, 3), (33, true, 4), (34, true, 2), (36, true, 2), (37, true, 4), (39, true, 6), (40, true, 25), (42, true, 8), (43, true, 4), (45, true, 3), (46, true, 3), (47, true, 3), (48, true, 4), (51, true, 4), (53, true, 4), (54, true, 4), (56, true, 3), (57, true, 3), (59, true, 3), (61, true, 4), (62, true, 4), (64, true, 4), (65, true, 4), (66, true, 3), (67, true, 3), (68, true, 3), (70, true, 4), (71, true, 3), (72, true, 3), (73, true, 3), (74, true, 6), (75, true, 3), (76, true, 4), (78, true, 4), (80, true, 4), (81, true, 4), (83, true, 2), (84, true, 2), (85, true, 1), (86, true, 2), (87, true, 6), (88, true, 6), (90, true, 6), (92, true, 39), (94, false, 6), (95, false, 25), (98, false, 8), (111, false, 39)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse6_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1477, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1445, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1449, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1492, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1545, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1513, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1481, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1560, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1556, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1477, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1445, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1449, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1492, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1545, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1513, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1481, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1560, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1556, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse6)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 1), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 1), (15, true, 1), (16, true, 1), (19, true, 2), (20, true, 2), (21, true, 1), (22, true, 2), (23, true, 2), (24, true, 2), (32, true, 2), (35, true, 2), (38, true, 2), (39, true, 8), (41, true, 8), (42, true, 7), (44, true, 2), (45, true, 1), (46, true, 1), (47, true, 1), (49, true, 2), (50, true, 2), (52, true, 2), (55, true, 2), (56, true, 1), (58, true, 1), (59, true, 1), (60, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (67, true, 2), (68, true, 1), (69, true, 2), (71, true, 2), (73, true, 1), (74, true, 2), (75, true, 1), (77, true, 2), (79, true, 2), (80, true, 2), (81, true, 1), (82, true, 1), (83, true, 2), (85, true, 1), (88, true, 2), (89, true, 2), (90, true, 2), (91, true, 9), (94, false, 8), (96, false, 8), (98, false, 7), (112, false, 9)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse6_subset r hr


end ProofLab.Erdos1011N41
