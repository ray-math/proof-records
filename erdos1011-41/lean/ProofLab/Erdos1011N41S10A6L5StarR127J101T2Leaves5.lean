import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse5)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (5, true, 10), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (14, true, 2), (15, true, 2), (17, true, 8), (18, true, 2), (19, true, 2), (20, true, 2), (23, true, 2), (25, true, 2), (27, true, 2), (33, true, 2), (36, true, 20), (39, true, 2), (40, true, 6), (41, true, 12), (42, true, 10), (44, true, 6), (49, true, 2), (50, true, 2), (51, true, 2), (59, true, 2), (60, true, 2), (61, true, 18), (62, true, 2), (63, true, 4), (65, true, 4), (67, true, 2), (70, true, 2), (71, true, 2), (72, true, 2), (76, true, 2), (79, true, 2), (81, true, 2), (82, true, 2), (84, true, 1), (85, true, 2), (86, true, 2), (87, true, 2), (88, true, 2), (89, true, 2), (90, true, 2), (91, false, 20), (92, true, 22), (93, false, 6), (94, false, 10), (95, false, 2), (96, false, 2), (97, true, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse5)
    (cert := [(0, true, 42), (3, true, 42), (4, true, 42), (5, true, 190), (8, true, 22), (9, true, 42), (10, true, 42), (11, true, 42), (12, true, 42), (13, true, 2), (14, true, 42), (15, true, 42), (16, true, 190), (17, true, 258), (18, true, 42), (19, true, 42), (20, true, 42), (21, true, 18), (22, true, 18), (24, true, 42), (26, true, 42), (27, true, 42), (28, true, 18), (29, true, 18), (30, true, 18), (31, true, 18), (32, true, 6), (33, true, 6), (34, true, 42), (35, true, 6), (36, true, 780), (37, true, 18), (38, true, 42), (41, true, 42), (42, true, 148), (43, true, 358), (44, true, 216), (45, true, 18), (46, true, 18), (47, true, 18), (48, true, 18), (49, true, 60), (50, true, 42), (52, true, 42), (53, true, 42), (54, true, 400), (55, true, 18), (56, true, 18), (57, true, 18), (58, true, 18), (59, true, 60), (60, true, 42), (61, true, 764), (62, true, 42), (63, true, 84), (64, true, 18), (66, true, 84), (67, true, 22), (68, true, 20), (69, true, 84), (73, true, 42), (74, true, 18), (75, true, 18), (76, true, 60), (77, true, 18), (78, true, 18), (79, true, 60), (80, true, 18), (81, true, 60), (82, true, 60), (83, true, 18), (84, true, 3), (85, true, 42), (86, true, 42), (87, true, 42), (88, true, 42), (89, true, 42), (91, false, 780), (92, true, 848), (93, false, 216), (94, false, 148), (95, false, 400), (96, true, 400)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse5_subset r hr


end ProofLab.Erdos1011N41
