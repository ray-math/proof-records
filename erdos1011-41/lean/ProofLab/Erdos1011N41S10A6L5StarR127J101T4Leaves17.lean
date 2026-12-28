import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse17

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1304, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1304, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse17)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (11, true, 8), (12, true, 8), (15, true, 5), (16, true, 5), (17, true, 4), (19, true, 4), (21, true, 4), (23, true, 1), (24, true, 4), (25, true, 3), (26, true, 2), (27, true, 1), (28, true, 4), (29, true, 5), (31, true, 8), (32, true, 3), (33, true, 2), (34, true, 8), (35, true, 143), (36, true, 102), (37, true, 8), (38, true, 4), (39, true, 33), (42, true, 5), (43, true, 4), (45, true, 4), (47, true, 8), (48, true, 8), (49, true, 8), (51, true, 5), (52, true, 5), (54, true, 5), (55, true, 5), (56, true, 13), (57, true, 4), (60, true, 4), (63, true, 4), (64, true, 5), (65, true, 5), (67, true, 5), (68, true, 5), (69, true, 13), (70, true, 4), (72, true, 8), (74, true, 5), (75, true, 4), (76, true, 4), (77, true, 4), (80, true, 8), (82, true, 4), (87, true, 5), (89, true, 5), (90, true, 13), (91, true, 5), (93, true, 5), (94, true, 13), (95, true, 5), (96, true, 13), (98, true, 1), (99, true, 3), (100, true, 8), (101, true, 8), (102, true, 110), (103, true, 41), (104, true, 8), (106, false, 13), (109, false, 102), (113, true, 12), (114, false, 33), (117, true, 20), (120, true, 151)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse17_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse17)
    (cert := [(0, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (13, true, 8), (14, true, 8), (15, true, 8), (16, true, 8), (18, true, 7), (19, true, 7), (20, true, 7), (22, true, 8), (26, true, 8), (27, true, 8), (30, true, 8), (33, true, 16), (36, true, 160), (37, true, 8), (38, true, 8), (40, true, 64), (41, true, 168), (42, true, 8), (44, true, 7), (46, true, 7), (47, true, 6), (48, true, 1), (50, true, 56), (51, true, 8), (52, true, 8), (53, true, 8), (55, true, 8), (56, true, 16), (57, true, 5), (58, true, 2), (59, true, 1), (61, true, 6), (62, true, 7), (64, true, 8), (65, true, 8), (66, true, 8), (68, true, 8), (69, true, 16), (71, true, 3), (73, true, 12), (74, true, 8), (77, true, 1), (78, true, 14), (79, true, 6), (81, true, 15), (83, true, 2), (84, true, 1), (85, true, 3), (86, true, 8), (88, true, 8), (90, true, 16), (92, true, 8), (93, true, 8), (94, true, 16), (96, true, 16), (97, true, 3), (98, true, 1), (100, true, 8), (101, true, 8), (102, true, 168), (103, true, 8), (105, true, 16), (106, false, 16), (109, false, 160), (111, false, 16), (113, true, 16), (114, true, 232), (115, false, 8), (116, false, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse17_subset r hr


end ProofLab.Erdos1011N41
