import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse424

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf848 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse424)
    (cert := [(2, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (9, true, 10), (10, true, 10), (11, true, 9), (12, true, 1), (13, true, 1), (15, true, 10), (16, true, 10), (18, true, 10), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 11), (25, true, 65), (26, true, 10), (27, true, 30), (28, true, 10), (29, true, 9), (32, true, 1), (33, true, 55), (34, true, 10), (38, true, 10), (39, true, 55), (41, true, 10), (42, true, 20), (44, true, 10), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 11), (51, true, 10), (54, true, 10), (55, true, 10), (58, true, 1), (59, true, 1), (61, true, 1), (63, true, 1), (64, true, 5), (65, true, 6), (66, true, 10), (67, true, 10), (70, true, 1), (72, true, 20), (73, true, 10), (75, true, 20), (77, true, 10), (79, true, 1), (80, true, 1), (81, true, 11), (83, true, 1), (84, true, 1), (85, true, 11), (87, true, 1), (88, true, 3), (89, true, 8), (90, true, 11), (92, true, 1), (93, true, 4), (94, true, 10), (95, true, 10), (97, true, 10), (98, true, 10), (100, true, 10), (101, true, 9), (102, true, 75), (103, true, 55), (104, true, 10), (106, false, 55), (108, true, 10), (109, true, 30), (111, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse424_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf849 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse424)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 4), (7, true, 4), (8, true, 16), (9, true, 4), (10, true, 4), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 4), (17, true, 4), (19, true, 4), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 6), (25, true, 66), (26, true, 2), (29, true, 4), (30, true, 4), (31, true, 2), (33, true, 78), (34, true, 4), (35, true, 20), (36, true, 4), (37, true, 4), (39, true, 62), (40, true, 12), (43, true, 4), (44, true, 4), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 6), (50, true, 16), (52, true, 4), (53, true, 4), (56, true, 4), (57, true, 2), (60, true, 2), (62, true, 2), (63, true, 2), (64, true, 6), (68, true, 4), (69, true, 4), (70, true, 2), (71, true, 8), (74, true, 4), (76, true, 8), (77, true, 4), (78, true, 2), (80, true, 2), (81, true, 6), (82, true, 2), (84, true, 2), (85, true, 6), (86, true, 2), (88, true, 6), (90, true, 6), (91, true, 1), (93, true, 1), (95, true, 4), (96, true, 4), (97, true, 4), (98, true, 4), (101, true, 4), (102, true, 68), (103, true, 78), (104, true, 24), (105, true, 4), (106, false, 62), (108, true, 4), (110, true, 4), (112, false, 16), (113, false, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse424_subset r hr


end ProofLab.Erdos1011N41
