import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse468

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf936 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse468)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 16), (11, true, 2), (12, true, 2), (13, true, 1), (15, true, 1), (17, true, 1), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (23, true, 4), (24, true, 22), (25, true, 58), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 58), (31, true, 2), (32, true, 2), (33, true, 2), (36, true, 1), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 56), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 4), (47, true, 20), (48, true, 1), (50, true, 1), (52, true, 1), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 4), (60, true, 1), (62, true, 2), (63, true, 2), (64, true, 1), (65, true, 1), (66, true, 1), (68, true, 1), (69, true, 2), (71, true, 2), (72, true, 2), (73, true, 4), (74, true, 2), (75, true, 2), (77, true, 4), (78, true, 2), (79, true, 4), (82, true, 4), (84, true, 1), (85, true, 2), (86, true, 2), (88, true, 2), (89, true, 2), (90, true, 2), (92, true, 80), (95, true, 58), (97, true, 3), (98, true, 2), (99, true, 3), (102, true, 4), (103, true, 4), (104, false, 20), (106, false, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse468_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf937 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse468)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (13, true, 2), (14, true, 2), (16, true, 2), (22, true, 2), (24, true, 2), (25, true, 2), (27, true, 8), (29, true, 8), (30, true, 2), (32, true, 2), (33, true, 2), (34, true, 6), (35, true, 6), (38, true, 2), (39, true, 2), (40, true, 2), (46, true, 2), (48, true, 2), (49, true, 4), (50, true, 2), (51, true, 2), (58, true, 2), (59, true, 2), (61, true, 2), (64, true, 4), (67, true, 2), (69, true, 4), (70, true, 2), (73, true, 2), (76, true, 2), (80, true, 2), (81, true, 2), (83, true, 1), (86, true, 2), (87, true, 2), (89, true, 2), (90, true, 2), (92, true, 4), (95, true, 8), (96, true, 2), (98, true, 8), (102, true, 4), (103, true, 8), (107, false, 4), (108, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse468_subset r hr


end ProofLab.Erdos1011N41
