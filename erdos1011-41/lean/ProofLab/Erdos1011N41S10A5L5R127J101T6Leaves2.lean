import ProofLab.Erdos1011N41S10A5L5R127J101T6Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1477, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1445, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1449, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1492, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1477, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1445, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1449, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1492, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse2)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (23, true, 1), (24, true, 1), (27, true, 1), (31, true, 2), (32, true, 2), (35, true, 2), (36, true, 2), (39, true, 10), (40, true, 16), (41, true, 2), (43, true, 1), (45, true, 1), (46, true, 1), (50, true, 2), (51, true, 2), (53, true, 2), (55, true, 2), (56, true, 1), (57, true, 1), (60, true, 1), (62, true, 2), (63, true, 2), (65, true, 2), (66, true, 2), (67, true, 1), (68, true, 1), (69, true, 1), (70, true, 2), (72, true, 1), (73, true, 2), (74, true, 1), (75, true, 2), (77, true, 2), (79, true, 2), (81, true, 2), (82, true, 2), (83, true, 2), (84, true, 1), (86, true, 2), (87, true, 2), (88, true, 2), (89, true, 2), (90, true, 6), (94, false, 10), (95, false, 16), (102, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1477, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1445, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1449, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1492, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1477, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1445, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1449, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1492, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse2)
    (cert := [(2, true, 6), (3, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (13, true, 5), (14, true, 5), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 3), (25, true, 3), (26, true, 3), (28, true, 1), (29, true, 1), (30, true, 1), (31, true, 2), (33, true, 5), (34, true, 5), (37, true, 4), (38, true, 1), (39, true, 39), (40, true, 24), (42, true, 5), (44, true, 3), (45, true, 3), (47, true, 3), (48, true, 1), (49, true, 4), (51, true, 4), (52, true, 1), (53, true, 5), (54, true, 5), (56, true, 3), (58, true, 3), (59, true, 3), (61, true, 5), (64, true, 5), (65, true, 5), (66, true, 5), (67, true, 6), (69, true, 3), (70, true, 5), (71, true, 3), (72, true, 3), (73, true, 3), (74, true, 3), (76, true, 6), (77, true, 5), (78, true, 5), (80, true, 5), (82, true, 5), (83, true, 5), (84, true, 2), (85, true, 1), (86, true, 6), (87, true, 6), (88, true, 6), (89, true, 6), (91, true, 24), (94, false, 39), (95, false, 24), (103, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse2_subset r hr


end ProofLab.Erdos1011N41
