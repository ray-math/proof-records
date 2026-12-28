import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse68

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf136 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse68)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (7, true, 12), (11, true, 12), (13, true, 5), (14, true, 3), (15, true, 2), (16, true, 6), (18, true, 6), (20, true, 6), (22, true, 5), (24, true, 5), (26, true, 5), (27, true, 5), (29, true, 2), (30, true, 9), (31, true, 6), (32, true, 123), (33, true, 5), (35, true, 6), (37, true, 6), (39, true, 6), (41, true, 5), (43, true, 5), (45, true, 5), (46, true, 5), (49, true, 17), (50, true, 6), (52, true, 6), (55, true, 6), (56, true, 5), (58, true, 5), (60, true, 5), (61, true, 5), (62, true, 17), (63, true, 6), (65, true, 12), (68, true, 5), (69, true, 12), (70, true, 6), (74, true, 6), (75, true, 6), (76, true, 6), (78, true, 2), (79, true, 1), (80, true, 2), (81, true, 5), (83, true, 17), (84, true, 12), (85, true, 12), (86, true, 135), (87, true, 6), (88, true, 6), (91, true, 5), (92, true, 5), (94, true, 17), (96, true, 5), (97, true, 17), (99, true, 5), (100, true, 1), (102, true, 12), (103, true, 135), (104, true, 12), (105, true, 12), (106, false, 17), (109, false, 123), (113, true, 171), (114, true, 12), (116, true, 12), (117, true, 12), (118, true, 12), (119, true, 12), (120, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse68_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf137 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse68)
    (cert := [(0, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (14, true, 2), (17, true, 1), (18, true, 1), (19, true, 1), (21, true, 2), (23, true, 2), (25, true, 2), (27, true, 2), (28, true, 4), (32, true, 14), (34, true, 2), (36, true, 1), (38, true, 1), (39, true, 1), (40, true, 2), (42, true, 2), (44, true, 2), (47, true, 2), (48, true, 4), (51, true, 1), (53, true, 1), (54, true, 1), (56, true, 2), (57, true, 2), (59, true, 2), (61, true, 2), (62, true, 4), (64, true, 2), (66, true, 1), (67, true, 2), (70, true, 1), (71, true, 2), (72, true, 1), (73, true, 2), (77, true, 2), (81, true, 2), (82, true, 4), (84, true, 2), (85, true, 2), (86, true, 16), (87, true, 1), (89, true, 1), (90, true, 2), (92, true, 2), (93, true, 4), (95, true, 2), (97, true, 4), (98, true, 1), (101, true, 2), (102, true, 2), (103, true, 16), (104, true, 2), (105, true, 2), (106, false, 4), (109, false, 14), (113, true, 22), (115, true, 2), (116, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse68_subset r hr


end ProofLab.Erdos1011N41
