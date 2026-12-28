import ProofLab.Erdos1011N41S10A5L5R127J101T6Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1477, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1445, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1449, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1477, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1445, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1449, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse1)
    (cert := [(1, true, 42), (2, true, 42), (3, true, 42), (4, true, 42), (5, true, 36), (6, true, 42), (10, true, 6), (11, true, 42), (12, true, 42), (13, true, 42), (15, true, 28), (16, true, 7), (20, true, 42), (21, true, 42), (22, true, 42), (23, true, 35), (26, true, 24), (27, true, 24), (28, true, 18), (29, true, 6), (30, true, 7), (31, true, 14), (32, true, 7), (33, true, 7), (34, true, 35), (36, true, 35), (37, true, 35), (38, true, 175), (39, true, 70), (41, true, 196), (43, true, 7), (44, true, 28), (46, true, 24), (47, true, 18), (48, true, 6), (49, true, 24), (50, true, 35), (52, true, 35), (53, true, 35), (56, true, 35), (57, true, 12), (58, true, 12), (60, true, 24), (61, true, 18), (62, true, 6), (63, true, 35), (65, true, 35), (68, true, 35), (69, true, 35), (71, true, 36), (72, true, 30), (74, true, 35), (75, true, 42), (76, true, 12), (77, true, 12), (78, true, 6), (80, true, 24), (81, true, 42), (82, true, 6), (83, true, 35), (84, true, 35), (86, true, 35), (88, true, 35), (90, true, 35), (91, true, 3), (92, true, 14), (93, true, 4), (94, true, 42), (97, true, 42), (98, true, 42), (99, true, 42), (101, true, 126), (103, false, 175), (104, false, 70), (107, false, 196), (110, false, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1477, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1445, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1449, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1477, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1445, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1449, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse1)
    (cert := [(0, true, 2), (3, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (24, true, 2), (25, true, 1), (27, true, 1), (29, true, 1), (31, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 6), (39, true, 14), (40, true, 2), (41, true, 4), (42, true, 2), (45, true, 1), (47, true, 1), (49, true, 1), (50, true, 2), (51, true, 2), (54, true, 2), (55, true, 2), (58, true, 1), (59, true, 1), (62, true, 1), (64, true, 2), (66, true, 2), (67, true, 2), (70, true, 2), (72, true, 2), (73, true, 1), (74, true, 2), (75, true, 1), (77, true, 2), (79, true, 1), (81, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (87, true, 2), (89, true, 2), (92, true, 1), (95, true, 2), (96, true, 2), (98, true, 2), (99, true, 2), (100, true, 6), (103, false, 6), (104, false, 14), (105, false, 2), (107, false, 4), (111, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse1_subset r hr


end ProofLab.Erdos1011N41
