import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse15

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1304, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1304, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse15)
    (cert := [(1, true, 14), (2, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (9, true, 14), (11, true, 14), (12, true, 14), (13, true, 6), (16, true, 6), (17, true, 7), (20, true, 7), (21, true, 7), (22, true, 6), (24, true, 6), (27, true, 4), (28, true, 2), (30, true, 6), (31, true, 2), (32, true, 4), (33, true, 14), (34, true, 108), (35, true, 14), (36, true, 14), (37, true, 190), (38, true, 68), (39, true, 6), (41, true, 7), (42, true, 7), (43, true, 14), (44, true, 14), (45, true, 7), (46, true, 2), (47, true, 4), (48, true, 6), (49, true, 6), (51, true, 6), (53, true, 20), (55, true, 7), (57, true, 7), (58, true, 7), (59, true, 6), (60, true, 6), (61, true, 6), (62, true, 6), (64, true, 20), (65, true, 7), (66, true, 14), (69, true, 6), (70, true, 7), (71, true, 14), (73, true, 7), (74, true, 7), (75, true, 7), (76, true, 6), (77, true, 6), (79, true, 20), (81, true, 6), (82, true, 6), (83, true, 20), (84, true, 6), (85, true, 20), (88, true, 6), (89, true, 1), (90, true, 14), (91, true, 14), (92, true, 122), (93, true, 82), (94, true, 14), (96, true, 28), (97, false, 20), (100, false, 108), (104, true, 218), (105, false, 68), (108, true, 28), (109, false, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse15_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1304, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1304, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse15)
    (cert := [(0, true, 14), (1, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (9, true, 14), (10, true, 14), (14, true, 8), (15, true, 6), (16, true, 2), (18, true, 7), (19, true, 7), (21, true, 7), (23, true, 8), (25, true, 2), (26, true, 6), (28, true, 8), (29, true, 4), (30, true, 4), (31, true, 14), (33, true, 8), (34, true, 34), (35, true, 14), (36, true, 7), (37, true, 230), (38, true, 182), (39, true, 8), (40, true, 7), (42, true, 7), (43, true, 14), (44, true, 14), (45, true, 14), (47, true, 8), (48, true, 8), (50, true, 8), (52, true, 8), (54, true, 22), (55, true, 7), (56, true, 7), (58, true, 7), (59, true, 8), (60, true, 8), (61, true, 8), (63, true, 8), (64, true, 22), (65, true, 7), (66, true, 7), (67, true, 7), (68, true, 6), (69, true, 2), (71, true, 14), (72, true, 7), (73, true, 7), (75, true, 14), (76, true, 8), (78, true, 8), (80, true, 22), (81, true, 8), (82, true, 8), (83, true, 22), (84, true, 8), (86, true, 22), (87, true, 1), (88, true, 6), (90, true, 14), (91, true, 14), (92, true, 48), (93, true, 196), (95, true, 14), (97, false, 22), (100, false, 34), (104, true, 251), (105, false, 182), (108, true, 35), (110, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse15_subset r hr


end ProofLab.Erdos1011N41
