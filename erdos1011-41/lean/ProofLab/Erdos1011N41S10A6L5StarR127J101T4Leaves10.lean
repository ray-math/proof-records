import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse10)
    (cert := [(0, true, 21), (2, true, 21), (4, true, 21), (6, true, 21), (7, true, 21), (8, true, 21), (9, true, 21), (10, true, 21), (11, true, 21), (13, true, 9), (15, true, 9), (16, true, 42), (18, true, 42), (19, true, 42), (23, true, 9), (24, true, 9), (26, true, 9), (28, true, 9), (29, true, 12), (30, true, 12), (31, true, 21), (32, true, 3), (33, true, 3), (34, true, 54), (35, true, 294), (36, true, 9), (37, true, 42), (39, true, 42), (41, true, 42), (43, true, 21), (44, true, 75), (47, true, 9), (48, true, 9), (49, true, 9), (50, true, 9), (51, true, 51), (52, true, 7), (53, true, 35), (54, true, 7), (55, true, 35), (56, true, 21), (57, true, 21), (60, true, 3), (61, true, 6), (63, true, 9), (65, true, 9), (66, true, 9), (68, true, 51), (69, true, 7), (71, true, 14), (73, true, 49), (74, true, 14), (76, true, 9), (77, true, 7), (78, true, 35), (79, true, 42), (81, true, 28), (82, true, 49), (83, true, 14), (84, true, 7), (85, true, 84), (89, true, 21), (90, true, 21), (92, true, 9), (94, true, 9), (96, true, 51), (98, true, 9), (99, true, 9), (101, true, 51), (102, true, 9), (103, true, 51), (104, true, 9), (105, true, 12), (108, true, 21), (109, true, 75), (111, true, 21), (113, false, 51), (114, false, 54), (117, false, 294), (118, true, 96), (119, true, 21), (120, false, 168)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse10_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse10)
    (cert := [(0, true, 24), (1, true, 24), (2, true, 24), (3, true, 24), (5, true, 24), (8, true, 24), (9, true, 24), (10, true, 12), (11, true, 24), (12, true, 12), (13, true, 24), (14, true, 36), (16, true, 13), (17, true, 13), (20, true, 5), (21, true, 8), (22, true, 36), (24, true, 36), (25, true, 36), (27, true, 12), (28, true, 24), (29, true, 72), (35, true, 396), (36, true, 36), (37, true, 2), (38, true, 11), (39, true, 11), (40, true, 2), (42, true, 13), (43, true, 24), (44, true, 24), (45, true, 24), (46, true, 12), (48, true, 36), (49, true, 36), (50, true, 36), (51, true, 72), (53, true, 13), (54, true, 13), (57, true, 11), (58, true, 2), (59, true, 36), (62, true, 36), (64, true, 36), (66, true, 36), (67, true, 72), (69, true, 22), (70, true, 11), (72, true, 16), (75, true, 36), (78, true, 24), (79, true, 11), (80, true, 14), (86, true, 19), (87, true, 8), (88, true, 22), (91, true, 36), (93, true, 12), (94, true, 24), (95, true, 72), (97, true, 36), (99, true, 36), (100, true, 72), (102, true, 36), (103, true, 72), (106, true, 13), (107, true, 5), (109, true, 24), (110, true, 24), (111, true, 24), (112, true, 24), (113, false, 72), (117, false, 396), (118, true, 48), (119, true, 24), (120, true, 24), (121, false, 624)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse10_subset r hr


end ProofLab.Erdos1011N41
