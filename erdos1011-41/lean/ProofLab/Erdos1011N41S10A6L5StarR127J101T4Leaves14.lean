import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse14

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse14)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (9, true, 7), (10, true, 14), (11, true, 6), (13, true, 14), (14, true, 7), (15, true, 14), (16, true, 6), (19, true, 7), (21, true, 7), (22, true, 7), (23, true, 6), (25, true, 2), (26, true, 4), (28, true, 6), (30, true, 6), (32, true, 4), (33, true, 8), (35, true, 8), (36, true, 190), (37, true, 28), (38, true, 14), (39, true, 14), (41, true, 148), (42, true, 6), (43, true, 7), (45, true, 7), (46, true, 7), (47, true, 6), (48, true, 6), (49, true, 6), (50, true, 6), (51, true, 20), (52, true, 7), (54, true, 7), (56, true, 7), (57, true, 6), (58, true, 6), (60, true, 6), (61, true, 6), (62, true, 20), (63, true, 14), (64, true, 7), (66, true, 2), (67, true, 4), (68, true, 7), (69, true, 7), (70, true, 7), (72, true, 7), (73, true, 7), (75, true, 7), (77, true, 6), (78, true, 6), (80, true, 20), (81, true, 6), (82, true, 6), (83, true, 20), (84, true, 6), (85, true, 20), (87, true, 3), (88, true, 4), (89, true, 14), (90, true, 14), (91, true, 42), (92, true, 162), (93, true, 21), (94, true, 35), (95, false, 20), (98, false, 28), (99, true, 190), (100, false, 21), (102, true, 28), (103, false, 148), (105, false, 35)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse14_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse14)
    (cert := [(0, true, 70), (1, true, 70), (2, true, 70), (3, true, 70), (4, true, 70), (5, true, 70), (6, true, 70), (7, true, 70), (8, true, 70), (9, true, 14), (10, true, 56), (11, true, 10), (12, true, 40), (16, true, 20), (17, true, 30), (18, true, 42), (20, true, 14), (21, true, 28), (22, true, 42), (24, true, 50), (25, true, 50), (27, true, 10), (29, true, 40), (31, true, 50), (33, true, 30), (34, true, 70), (35, true, 20), (37, true, 230), (38, true, 70), (39, true, 70), (40, true, 1350), (41, true, 1050), (42, true, 50), (43, true, 14), (44, true, 28), (45, true, 42), (47, true, 50), (48, true, 50), (49, true, 50), (50, true, 50), (51, true, 120), (52, true, 42), (53, true, 42), (55, true, 42), (57, true, 50), (59, true, 50), (60, true, 50), (61, true, 50), (62, true, 120), (63, true, 70), (64, true, 14), (65, true, 28), (66, true, 20), (67, true, 30), (69, true, 70), (70, true, 42), (71, true, 14), (72, true, 28), (73, true, 14), (74, true, 70), (76, true, 14), (77, true, 50), (79, true, 50), (80, true, 120), (81, true, 50), (82, true, 50), (83, true, 120), (84, true, 50), (85, true, 120), (86, true, 7), (87, true, 25), (88, true, 3), (89, true, 70), (90, true, 70), (91, true, 300), (92, true, 1120), (93, true, 70), (95, false, 120), (98, false, 230), (100, false, 70), (102, true, 1490), (103, false, 1050), (106, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse14_subset r hr


end ProofLab.Erdos1011N41
