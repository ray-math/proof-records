import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse160

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf320 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse160)
    (cert := [(0, true, 5), (2, true, 3), (3, true, 5), (4, true, 5), (5, true, 5), (6, true, 5), (7, true, 5), (8, true, 5), (9, true, 15), (10, true, 1), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 1), (16, true, 6), (18, true, 1), (19, true, 5), (21, true, 5), (22, true, 1), (23, true, 1), (24, true, 5), (26, true, 3), (27, true, 3), (30, true, 6), (31, true, 1), (32, true, 5), (33, true, 6), (35, true, 2), (36, true, 10), (39, true, 46), (40, true, 123), (41, true, 153), (42, true, 10), (43, true, 15), (44, true, 6), (46, true, 4), (47, true, 2), (48, true, 5), (49, true, 80), (50, true, 5), (52, true, 6), (53, true, 6), (54, true, 6), (56, true, 6), (57, true, 6), (59, true, 6), (60, true, 12), (63, true, 6), (64, true, 29), (68, true, 2), (69, true, 4), (70, true, 6), (71, true, 6), (73, true, 6), (74, true, 6), (76, true, 6), (77, true, 12), (81, true, 12), (82, true, 6), (84, true, 12), (85, true, 2), (87, true, 4), (88, true, 4), (90, true, 8), (91, true, 6), (93, true, 6), (94, true, 12), (96, true, 6), (97, true, 6), (99, true, 12), (100, true, 6), (101, true, 12), (103, true, 12), (104, true, 3), (106, true, 5), (107, true, 128), (108, true, 46), (109, true, 5), (110, true, 5), (111, true, 5), (113, false, 123), (114, true, 153), (115, false, 46), (116, false, 6), (117, false, 15), (118, false, 10), (120, true, 90), (121, false, 29)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse160_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf321 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse160)
    (cert := [(0, true, 14), (1, true, 14), (3, true, 14), (4, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (9, true, 28), (11, true, 8), (12, true, 14), (14, true, 6), (17, true, 6), (20, true, 14), (22, true, 14), (23, true, 14), (25, true, 2), (28, true, 4), (29, true, 6), (31, true, 6), (34, true, 6), (35, true, 14), (37, true, 2), (38, true, 4), (39, true, 168), (40, true, 44), (41, true, 100), (42, true, 14), (43, true, 28), (45, true, 6), (46, true, 14), (48, true, 14), (50, true, 14), (51, true, 14), (53, true, 14), (55, true, 6), (56, true, 6), (58, true, 6), (59, true, 6), (61, true, 20), (62, true, 14), (65, true, 14), (66, true, 182), (67, true, 14), (69, true, 14), (70, true, 14), (72, true, 6), (73, true, 6), (75, true, 6), (76, true, 6), (78, true, 20), (79, true, 14), (80, true, 14), (82, true, 6), (83, true, 28), (86, true, 14), (89, true, 14), (90, true, 14), (92, true, 6), (93, true, 6), (95, true, 20), (96, true, 6), (98, true, 6), (99, true, 20), (100, true, 6), (102, true, 20), (103, true, 20), (104, true, 3), (105, true, 4), (107, true, 58), (108, true, 182), (109, true, 14), (110, true, 14), (111, true, 14), (113, false, 44), (114, true, 100), (115, false, 168), (116, false, 14), (117, false, 28), (118, false, 14), (120, true, 28), (121, true, 210), (122, false, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse160_subset r hr


end ProofLab.Erdos1011N41
