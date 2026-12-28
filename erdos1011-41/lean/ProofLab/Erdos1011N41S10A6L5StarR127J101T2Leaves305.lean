import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse305

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf610 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse305)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 1), (9, true, 2), (11, true, 2), (12, true, 1), (13, true, 1), (14, true, 1), (16, true, 2), (17, true, 2), (19, true, 2), (21, true, 2), (23, true, 4), (26, true, 40), (27, true, 38), (28, true, 2), (29, true, 24), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 1), (35, true, 1), (37, true, 1), (38, true, 22), (40, true, 2), (42, true, 2), (43, true, 2), (45, true, 2), (46, true, 4), (47, true, 1), (48, true, 1), (50, true, 1), (51, true, 2), (52, true, 2), (53, true, 1), (54, true, 1), (56, true, 2), (57, true, 4), (58, true, 2), (59, true, 24), (60, true, 2), (61, true, 2), (62, true, 1), (63, true, 2), (64, true, 1), (65, true, 1), (66, true, 1), (67, true, 1), (68, true, 2), (71, true, 2), (72, true, 2), (73, true, 4), (74, true, 1), (75, true, 1), (76, true, 2), (77, true, 4), (78, true, 2), (80, true, 4), (82, true, 4), (83, true, 1), (84, true, 2), (85, true, 2), (86, true, 40), (87, true, 2), (89, true, 40), (90, false, 38), (91, true, 2), (95, true, 28), (96, true, 24), (97, true, 4), (98, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse305_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf611 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse305)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 2), (18, true, 2), (20, true, 2), (22, true, 2), (24, true, 4), (25, true, 2), (27, true, 38), (28, true, 2), (29, true, 2), (30, true, 62), (31, true, 2), (32, true, 2), (34, true, 1), (35, true, 1), (36, true, 1), (39, true, 2), (40, true, 2), (41, true, 22), (42, true, 2), (44, true, 2), (45, true, 2), (46, true, 4), (47, true, 1), (48, true, 1), (49, true, 1), (51, true, 2), (52, true, 2), (55, true, 2), (56, true, 2), (57, true, 4), (58, true, 2), (59, true, 24), (60, true, 2), (61, true, 2), (62, true, 1), (63, true, 2), (64, true, 1), (65, true, 1), (66, true, 1), (68, true, 1), (69, true, 2), (70, true, 2), (72, true, 2), (73, true, 4), (75, true, 2), (76, true, 2), (77, true, 4), (79, true, 2), (81, true, 4), (82, true, 4), (83, true, 1), (84, true, 2), (85, true, 2), (86, true, 40), (87, true, 2), (89, true, 2), (90, false, 38), (91, true, 2), (95, true, 28), (96, true, 64), (97, true, 2), (98, true, 2), (99, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse305_subset r hr


end ProofLab.Erdos1011N41
