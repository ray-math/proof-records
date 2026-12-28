import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse420

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf840 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse420)
    (cert := [(0, true, 20), (2, true, 20), (3, true, 20), (4, true, 20), (5, true, 20), (7, true, 20), (8, true, 20), (9, true, 20), (10, true, 100), (11, true, 18), (12, true, 2), (13, true, 2), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (22, true, 22), (25, true, 40), (26, true, 18), (27, true, 150), (28, true, 180), (29, true, 80), (31, true, 80), (32, true, 2), (33, true, 150), (34, true, 20), (36, true, 20), (37, true, 130), (38, true, 20), (41, true, 20), (42, true, 20), (43, true, 20), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 22), (50, true, 20), (51, true, 20), (52, true, 20), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 20), (58, true, 2), (59, true, 20), (60, true, 20), (62, true, 2), (64, true, 40), (66, true, 20), (69, true, 40), (70, true, 20), (72, true, 2), (73, true, 2), (74, true, 22), (75, true, 2), (76, true, 2), (77, true, 22), (78, true, 2), (79, true, 10), (80, true, 12), (81, true, 22), (82, true, 1), (83, true, 9), (85, true, 20), (86, true, 20), (87, true, 20), (90, true, 18), (91, true, 330), (93, true, 150), (94, true, 20), (96, false, 130), (98, true, 40), (99, true, 40), (100, false, 80), (102, false, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse420_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf841 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse420)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (11, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (21, true, 2), (23, true, 8), (24, true, 2), (25, true, 8), (28, true, 2), (30, true, 2), (33, true, 8), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 6), (39, true, 2), (40, true, 6), (42, true, 2), (48, true, 2), (49, true, 2), (51, true, 2), (52, true, 2), (57, true, 2), (60, true, 2), (61, true, 2), (63, true, 2), (65, true, 2), (67, true, 2), (68, true, 4), (71, true, 2), (74, true, 2), (77, true, 2), (80, true, 2), (81, true, 2), (83, true, 1), (84, true, 2), (85, true, 2), (86, true, 2), (87, true, 2), (88, true, 2), (91, true, 2), (92, true, 10), (93, true, 8), (94, true, 4), (96, false, 6), (98, true, 2), (99, true, 8), (102, true, 2), (103, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse420_subset r hr


end ProofLab.Erdos1011N41
