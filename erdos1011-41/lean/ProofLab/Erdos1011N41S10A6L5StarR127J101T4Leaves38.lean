import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse38

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf76 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse38)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (9, true, 14), (10, true, 14), (11, true, 14), (13, true, 14), (15, true, 14), (16, true, 11), (17, true, 3), (18, true, 8), (19, true, 11), (21, true, 14), (22, true, 14), (24, true, 14), (26, true, 14), (28, true, 28), (29, true, 420), (30, true, 238), (33, true, 84), (34, true, 14), (37, true, 11), (38, true, 11), (39, true, 11), (40, true, 14), (41, true, 3), (42, true, 14), (43, true, 14), (44, true, 14), (45, true, 3), (46, true, 14), (48, true, 14), (51, true, 14), (52, true, 14), (53, true, 28), (55, true, 11), (56, true, 6), (57, true, 5), (59, true, 11), (60, true, 14), (62, true, 84), (63, true, 14), (66, true, 14), (67, true, 14), (68, true, 28), (70, true, 1), (71, true, 24), (72, true, 14), (75, true, 3), (76, true, 22), (77, true, 8), (78, true, 25), (79, true, 5), (80, true, 3), (82, true, 14), (83, true, 14), (84, true, 28), (87, true, 14), (88, true, 14), (89, true, 28), (91, true, 14), (92, true, 28), (93, true, 4), (94, true, 3), (95, true, 252), (96, true, 14), (97, true, 84), (98, true, 14), (99, false, 28), (102, false, 84), (103, true, 420), (105, false, 84), (108, true, 62), (110, false, 238)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse38_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf77 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse38)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (14, true, 2), (16, true, 1), (18, true, 1), (19, true, 1), (20, true, 2), (22, true, 2), (23, true, 2), (25, true, 2), (27, true, 4), (31, true, 18), (32, true, 46), (33, true, 40), (35, true, 2), (36, true, 16), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 2), (41, true, 1), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 17), (47, true, 2), (49, true, 2), (50, true, 2), (52, true, 2), (54, true, 4), (55, true, 1), (56, true, 1), (58, true, 1), (61, true, 2), (62, true, 4), (64, true, 2), (65, true, 2), (67, true, 2), (69, true, 4), (70, true, 2), (71, true, 1), (73, true, 2), (74, true, 1), (75, true, 1), (76, true, 1), (78, true, 3), (81, true, 2), (83, true, 2), (85, true, 4), (86, true, 2), (88, true, 2), (90, true, 4), (91, true, 2), (92, true, 4), (94, true, 1), (95, true, 2), (96, true, 2), (97, true, 40), (98, true, 2), (99, false, 4), (102, false, 40), (105, false, 4), (108, true, 26), (109, false, 16), (110, true, 64)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse38_subset r hr


end ProofLab.Erdos1011N41
