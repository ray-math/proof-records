import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse227

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf454 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse227)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (3, true, 20), (8, true, 20), (9, true, 60), (10, true, 20), (11, true, 18), (12, true, 2), (13, true, 2), (14, true, 20), (15, true, 20), (17, true, 20), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 22), (23, true, 20), (25, true, 130), (27, true, 40), (28, true, 40), (30, true, 18), (31, true, 2), (32, true, 110), (33, true, 20), (34, true, 20), (36, true, 20), (37, true, 20), (40, true, 40), (41, true, 50), (42, true, 20), (43, true, 20), (44, true, 100), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 22), (51, true, 20), (53, true, 20), (54, true, 20), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 16), (61, true, 6), (62, true, 20), (63, true, 20), (65, true, 2), (66, true, 20), (67, true, 20), (69, true, 20), (70, true, 40), (72, true, 20), (73, true, 2), (74, true, 2), (75, true, 22), (76, true, 2), (77, true, 2), (78, true, 22), (79, true, 2), (80, true, 22), (81, true, 10), (82, true, 12), (83, true, 1), (84, true, 9), (86, true, 20), (87, true, 20), (88, true, 20), (89, true, 20), (90, true, 20), (91, false, 40), (92, true, 120), (93, true, 130), (94, true, 18), (95, false, 110), (96, true, 20), (97, true, 110), (98, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse227_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf455 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse227)
    (cert := [(0, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 6), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (14, true, 2), (16, true, 2), (17, true, 2), (22, true, 2), (24, true, 2), (25, true, 10), (26, true, 2), (29, true, 2), (30, true, 2), (32, true, 8), (33, true, 2), (34, true, 2), (35, true, 2), (37, true, 6), (38, true, 4), (39, true, 6), (40, true, 4), (41, true, 14), (42, true, 2), (43, true, 2), (49, true, 2), (50, true, 2), (52, true, 2), (55, true, 2), (61, true, 2), (64, true, 4), (66, true, 4), (68, true, 4), (71, true, 4), (72, true, 2), (75, true, 2), (78, true, 2), (80, true, 2), (81, true, 2), (84, true, 1), (85, true, 2), (87, true, 2), (88, true, 2), (90, true, 2), (92, true, 2), (93, true, 12), (94, true, 2), (95, false, 8), (96, true, 2), (97, true, 34), (98, true, 2), (99, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse227_subset r hr


end ProofLab.Erdos1011N41
