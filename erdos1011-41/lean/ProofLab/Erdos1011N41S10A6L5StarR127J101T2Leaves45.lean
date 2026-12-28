import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse45

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf90 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse45)
    (cert := [(0, true, 138), (1, true, 14), (2, true, 104), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 10), (8, true, 4), (9, true, 14), (10, true, 14), (11, true, 14), (12, true, 14), (14, true, 4), (16, true, 4), (17, true, 14), (20, true, 14), (21, true, 14), (24, true, 4), (25, true, 4), (28, true, 4), (30, true, 4), (32, true, 6), (33, true, 6), (34, true, 6), (35, true, 138), (36, true, 152), (37, true, 124), (40, true, 14), (41, true, 134), (42, true, 4), (44, true, 94), (45, true, 14), (48, true, 14), (49, true, 14), (51, true, 4), (52, true, 4), (53, true, 4), (54, true, 4), (55, true, 18), (56, true, 14), (59, true, 14), (60, true, 14), (62, true, 4), (64, true, 4), (65, true, 4), (66, true, 4), (67, true, 18), (68, true, 94), (69, true, 28), (72, true, 4), (73, true, 14), (74, true, 14), (77, true, 14), (80, true, 28), (82, true, 14), (85, true, 4), (87, true, 4), (89, true, 18), (90, true, 4), (91, true, 4), (92, true, 18), (93, true, 4), (94, true, 18), (95, true, 18), (97, true, 4), (98, true, 3), (99, true, 138), (100, true, 14), (101, true, 138), (102, true, 14), (103, true, 14), (104, false, 134), (105, true, 94), (106, true, 14), (108, false, 14), (109, false, 108), (110, true, 290), (111, false, 124)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse45_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf91 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse45)
    (cert := [(0, true, 2), (1, true, 12), (3, true, 2), (4, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (15, true, 2), (18, true, 2), (19, true, 2), (22, true, 2), (23, true, 2), (26, true, 2), (27, true, 2), (29, true, 2), (31, true, 4), (36, true, 4), (38, true, 32), (39, true, 2), (40, true, 2), (41, true, 42), (42, true, 2), (43, true, 30), (44, true, 10), (46, true, 2), (47, true, 2), (49, true, 2), (50, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 4), (57, true, 2), (58, true, 2), (61, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 4), (68, true, 40), (70, true, 4), (71, true, 2), (75, true, 2), (76, true, 2), (78, true, 2), (79, true, 2), (81, true, 2), (83, true, 2), (84, true, 2), (86, true, 2), (88, true, 4), (90, true, 2), (91, true, 2), (92, true, 4), (93, true, 2), (94, true, 4), (95, true, 4), (96, true, 1), (99, true, 2), (100, true, 2), (101, true, 2), (102, true, 2), (103, true, 2), (104, false, 42), (105, true, 40), (106, true, 2), (108, false, 2), (109, false, 12), (110, true, 4), (111, true, 34), (113, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse45_subset r hr


end ProofLab.Erdos1011N41
