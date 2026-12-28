import ProofLab.Erdos1011N41S10A5L5R127J101T6Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1477, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1477, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse0)
    (cert := [(0, true, 42), (1, true, 42), (4, true, 42), (6, true, 36), (7, true, 42), (8, true, 42), (11, true, 6), (12, true, 42), (13, true, 42), (14, true, 42), (16, true, 35), (19, true, 42), (20, true, 42), (21, true, 42), (22, true, 35), (24, true, 24), (25, true, 18), (26, true, 6), (28, true, 18), (29, true, 6), (30, true, 14), (31, true, 7), (32, true, 14), (33, true, 7), (34, true, 28), (35, true, 35), (37, true, 28), (38, true, 7), (39, true, 245), (40, true, 98), (41, true, 98), (42, true, 35), (44, true, 24), (45, true, 6), (46, true, 18), (47, true, 24), (48, true, 28), (49, true, 7), (50, true, 35), (52, true, 35), (53, true, 35), (54, true, 24), (55, true, 24), (57, true, 24), (58, true, 35), (60, true, 35), (63, true, 35), (65, true, 35), (66, true, 18), (67, true, 42), (68, true, 6), (70, true, 35), (72, true, 36), (74, true, 18), (75, true, 12), (77, true, 6), (78, true, 42), (79, true, 18), (82, true, 6), (83, true, 6), (84, true, 35), (86, true, 35), (87, true, 35), (90, true, 35), (91, true, 35), (93, true, 3), (94, true, 14), (95, true, 4), (96, true, 42), (97, true, 42), (100, true, 42), (101, true, 42), (103, true, 126), (105, false, 245), (106, false, 98), (109, false, 98), (110, false, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1477, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1445, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1477, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1445, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 14), (3, true, 14), (5, true, 12), (9, true, 14), (10, true, 12), (11, true, 14), (12, true, 14), (13, true, 14), (14, true, 14), (15, true, 14), (17, true, 14), (18, true, 14), (23, true, 14), (24, true, 8), (25, true, 8), (27, true, 2), (28, true, 6), (31, true, 14), (34, true, 14), (36, true, 14), (37, true, 14), (40, true, 154), (41, true, 28), (43, true, 14), (44, true, 8), (45, true, 8), (47, true, 8), (48, true, 14), (51, true, 14), (52, true, 14), (53, true, 14), (54, true, 8), (55, true, 2), (56, true, 6), (57, true, 8), (59, true, 14), (61, true, 14), (62, true, 14), (64, true, 14), (66, true, 4), (67, true, 14), (69, true, 4), (71, true, 14), (72, true, 6), (73, true, 4), (74, true, 12), (76, true, 2), (78, true, 12), (79, true, 6), (80, true, 2), (81, true, 2), (83, true, 2), (85, true, 14), (86, true, 14), (88, true, 14), (89, true, 14), (91, true, 14), (92, true, 1), (94, true, 6), (98, true, 14), (99, true, 14), (100, true, 14), (101, true, 14), (102, true, 28), (106, false, 154), (109, false, 28), (111, false, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse0_subset r hr


end ProofLab.Erdos1011N41
