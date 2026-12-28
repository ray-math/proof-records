import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse4)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (19, true, 2), (20, true, 2), (21, true, 27), (24, true, 2), (25, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 51), (44, true, 4), (46, true, 2), (47, true, 2), (48, true, 4), (54, true, 4), (56, true, 4), (59, true, 4), (60, true, 2), (61, true, 2), (66, true, 4), (67, true, 25), (71, true, 8), (75, true, 8), (77, true, 4), (80, true, 7), (81, true, 1), (82, true, 2), (83, true, 2), (86, true, 2), (87, true, 2), (91, true, 4), (93, true, 4), (94, true, 4), (96, true, 2), (97, true, 2), (98, true, 2), (99, true, 2), (100, true, 2), (102, false, 51), (103, false, 25), (105, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse4)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (4, true, 2), (5, true, 12), (6, true, 14), (8, true, 14), (9, true, 14), (10, true, 12), (11, true, 14), (12, true, 14), (13, true, 14), (15, true, 52), (16, true, 14), (17, true, 14), (18, true, 14), (22, true, 2), (23, true, 2), (26, true, 14), (27, true, 14), (29, true, 14), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 6), (36, true, 10), (41, true, 152), (42, true, 2), (43, true, 14), (45, true, 41), (49, true, 38), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 16), (55, true, 14), (57, true, 2), (58, true, 12), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 16), (68, true, 79), (69, true, 14), (70, true, 14), (71, true, 14), (72, true, 2), (73, true, 11), (74, true, 17), (76, true, 14), (78, true, 14), (79, true, 14), (82, true, 14), (84, true, 2), (85, true, 2), (88, true, 16), (89, true, 2), (90, true, 2), (91, true, 16), (92, true, 2), (93, true, 16), (94, true, 16), (95, true, 1), (96, true, 6), (98, true, 14), (99, true, 14), (100, true, 14), (101, true, 14), (102, false, 152), (103, true, 93), (104, false, 38), (106, false, 14), (107, false, 14), (108, false, 55)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse4_subset r hr


end ProofLab.Erdos1011N41
