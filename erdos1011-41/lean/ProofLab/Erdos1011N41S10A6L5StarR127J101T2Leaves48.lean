import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse48

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf96 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse48)
    (cert := [(0, true, 26), (1, true, 26), (2, true, 26), (5, true, 26), (6, true, 182), (10, true, 26), (11, true, 26), (12, true, 26), (13, true, 26), (14, true, 26), (16, true, 6), (17, true, 6), (18, true, 26), (19, true, 26), (22, true, 26), (24, true, 6), (25, true, 2), (27, true, 4), (29, true, 6), (31, true, 6), (33, true, 8), (34, true, 14), (35, true, 10), (36, true, 26), (37, true, 182), (39, true, 220), (40, true, 6), (41, true, 130), (42, true, 156), (43, true, 26), (45, true, 156), (49, true, 26), (51, true, 26), (52, true, 26), (53, true, 6), (55, true, 6), (56, true, 6), (57, true, 6), (58, true, 32), (60, true, 26), (61, true, 26), (62, true, 26), (63, true, 6), (65, true, 6), (66, true, 6), (67, true, 6), (68, true, 32), (69, true, 182), (71, true, 52), (73, true, 6), (74, true, 52), (77, true, 26), (79, true, 26), (81, true, 26), (82, true, 26), (84, true, 6), (86, true, 6), (87, true, 24), (88, true, 8), (90, true, 6), (91, true, 6), (92, true, 32), (93, true, 6), (94, true, 32), (95, true, 32), (96, true, 6), (97, true, 7), (100, true, 26), (101, true, 26), (102, true, 26), (103, true, 26), (104, false, 220), (105, true, 182), (106, true, 52), (109, true, 260), (110, false, 156), (111, true, 26), (112, true, 182)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse48_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf97 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse48)
    (cert := [(0, true, 4), (2, true, 1), (3, true, 4), (4, true, 4), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 3), (10, true, 4), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 1), (17, true, 1), (18, true, 4), (20, true, 4), (21, true, 4), (23, true, 1), (26, true, 1), (28, true, 1), (30, true, 1), (32, true, 2), (34, true, 3), (38, true, 4), (39, true, 35), (40, true, 1), (42, true, 4), (44, true, 4), (46, true, 4), (47, true, 23), (48, true, 4), (50, true, 4), (51, true, 4), (52, true, 8), (54, true, 1), (55, true, 1), (56, true, 1), (57, true, 1), (58, true, 5), (59, true, 23), (61, true, 4), (62, true, 4), (64, true, 1), (65, true, 1), (66, true, 1), (67, true, 1), (68, true, 5), (70, true, 19), (72, true, 8), (73, true, 1), (75, true, 8), (76, true, 4), (78, true, 4), (80, true, 4), (83, true, 1), (85, true, 1), (88, true, 3), (89, true, 2), (90, true, 1), (91, true, 1), (92, true, 5), (93, true, 1), (94, true, 5), (95, true, 5), (96, true, 1), (97, true, 1), (98, true, 4), (99, true, 3), (100, true, 4), (101, true, 4), (102, true, 4), (104, false, 35), (105, true, 19), (106, true, 12), (108, false, 4), (110, true, 31), (111, false, 4), (113, false, 27)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse48_subset r hr


end ProofLab.Erdos1011N41
