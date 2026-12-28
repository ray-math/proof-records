import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse72

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf144 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse72)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (8, true, 10), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (15, true, 2), (17, true, 2), (19, true, 2), (21, true, 2), (22, true, 2), (24, true, 2), (26, true, 2), (28, true, 2), (29, true, 4), (31, true, 30), (32, true, 2), (33, true, 40), (34, true, 2), (35, true, 2), (37, true, 28), (39, true, 8), (40, true, 2), (41, true, 2), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 4), (49, true, 2), (52, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 4), (60, true, 2), (61, true, 32), (64, true, 2), (65, true, 2), (66, true, 2), (69, true, 4), (71, true, 2), (72, true, 2), (75, true, 2), (76, true, 2), (77, true, 2), (79, true, 2), (81, true, 4), (83, true, 2), (84, true, 2), (85, true, 4), (86, true, 2), (87, true, 4), (88, true, 4), (89, true, 1), (90, true, 2), (93, true, 2), (94, true, 2), (95, true, 2), (96, false, 40), (97, true, 34), (98, true, 2), (102, true, 32), (104, false, 10), (105, false, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse72_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf145 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse72)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (14, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (20, true, 2), (23, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (30, true, 4), (31, true, 24), (33, true, 40), (34, true, 2), (36, true, 2), (38, true, 2), (39, true, 4), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 4), (50, true, 2), (51, true, 22), (52, true, 2), (53, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 4), (61, true, 2), (62, true, 22), (63, true, 2), (65, true, 2), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (73, true, 2), (74, true, 2), (76, true, 2), (78, true, 2), (80, true, 2), (82, true, 4), (83, true, 2), (84, true, 2), (85, true, 4), (86, true, 2), (87, true, 4), (88, true, 4), (89, true, 1), (91, true, 2), (92, true, 2), (94, true, 2), (95, true, 2), (96, false, 40), (97, true, 24), (98, true, 4), (102, true, 24), (104, false, 6), (105, true, 2), (107, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse72_subset r hr


end ProofLab.Erdos1011N41
