import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse369

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf738 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse369)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (5, true, 12), (9, true, 12), (10, true, 12), (11, true, 2), (13, true, 2), (14, true, 12), (15, true, 12), (17, true, 12), (18, true, 2), (20, true, 2), (22, true, 2), (23, true, 2), (24, true, 14), (26, true, 12), (27, true, 12), (28, true, 88), (29, true, 12), (30, true, 12), (31, true, 2), (32, true, 90), (33, true, 78), (34, true, 12), (36, true, 12), (42, true, 12), (43, true, 48), (44, true, 12), (45, true, 2), (46, true, 12), (47, true, 12), (48, true, 2), (50, true, 2), (51, true, 2), (52, true, 14), (56, true, 12), (57, true, 12), (59, true, 36), (62, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 4), (68, true, 10), (69, true, 24), (70, true, 2), (73, true, 24), (74, true, 12), (75, true, 24), (77, true, 2), (78, true, 2), (79, true, 14), (80, true, 2), (81, true, 2), (82, true, 14), (84, true, 2), (86, true, 14), (87, true, 4), (88, true, 10), (89, true, 1), (90, true, 5), (93, true, 12), (94, true, 12), (95, true, 12), (96, true, 12), (97, true, 12), (99, true, 88), (101, true, 24), (102, true, 90), (103, false, 78), (104, true, 12), (105, false, 12), (108, true, 48), (109, true, 12), (110, true, 12), (111, true, 24), (112, false, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse369_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf739 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse369)
    (cert := [(3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (12, true, 2), (13, true, 2), (14, true, 1), (15, true, 1), (16, true, 1), (19, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (25, true, 4), (26, true, 32), (27, true, 2), (28, true, 26), (30, true, 2), (31, true, 2), (32, true, 50), (33, true, 18), (34, true, 1), (35, true, 30), (37, true, 1), (38, true, 1), (39, true, 2), (40, true, 2), (41, true, 1), (42, true, 1), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (53, true, 4), (54, true, 8), (55, true, 1), (58, true, 1), (60, true, 2), (61, true, 3), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 4), (69, true, 3), (70, true, 2), (71, true, 1), (72, true, 2), (76, true, 3), (77, true, 2), (78, true, 2), (79, true, 4), (80, true, 2), (81, true, 2), (83, true, 4), (85, true, 2), (86, true, 4), (87, true, 4), (91, true, 1), (92, true, 2), (93, true, 2), (95, true, 2), (96, true, 2), (97, true, 2), (99, true, 26), (101, true, 34), (102, true, 50), (103, false, 18), (104, true, 2), (107, true, 6), (108, true, 2), (110, true, 2), (111, true, 4), (112, true, 4), (113, false, 30), (114, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse369_subset r hr


end ProofLab.Erdos1011N41
