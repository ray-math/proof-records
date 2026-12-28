import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse62

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf124 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse62)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (7, true, 12), (11, true, 12), (12, true, 12), (14, true, 5), (16, true, 3), (17, true, 2), (18, true, 6), (20, true, 6), (23, true, 6), (25, true, 5), (27, true, 5), (29, true, 5), (30, true, 5), (33, true, 2), (34, true, 9), (35, true, 6), (36, true, 123), (37, true, 5), (38, true, 6), (40, true, 6), (42, true, 6), (44, true, 5), (46, true, 5), (48, true, 5), (49, true, 5), (51, true, 17), (52, true, 6), (54, true, 6), (56, true, 6), (57, true, 5), (58, true, 5), (59, true, 5), (61, true, 5), (63, true, 17), (65, true, 6), (67, true, 12), (69, true, 5), (70, true, 12), (71, true, 6), (73, true, 6), (74, true, 6), (75, true, 6), (77, true, 2), (78, true, 1), (79, true, 2), (80, true, 5), (82, true, 17), (83, true, 12), (84, true, 12), (85, true, 135), (86, true, 6), (87, true, 6), (90, true, 5), (92, true, 5), (94, true, 17), (96, true, 5), (97, true, 17), (99, true, 5), (100, true, 1), (102, true, 12), (103, true, 12), (104, true, 135), (105, true, 12), (106, true, 12), (107, false, 17), (110, false, 123), (114, true, 171), (117, true, 12), (118, true, 12), (119, true, 12), (120, true, 12), (121, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse62_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf125 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse62)
    (cert := [(0, true, 1), (3, true, 2), (4, true, 1), (5, true, 1), (6, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (15, true, 2), (19, true, 1), (21, true, 1), (22, true, 1), (24, true, 2), (26, true, 2), (28, true, 2), (31, true, 2), (32, true, 4), (36, true, 14), (37, true, 2), (39, true, 1), (40, true, 1), (41, true, 1), (43, true, 2), (45, true, 2), (47, true, 2), (49, true, 2), (50, true, 4), (53, true, 1), (54, true, 1), (55, true, 1), (57, true, 2), (58, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (64, true, 2), (66, true, 2), (67, true, 1), (68, true, 2), (70, true, 1), (71, true, 2), (72, true, 1), (73, true, 2), (76, true, 2), (80, true, 2), (81, true, 4), (83, true, 2), (84, true, 2), (85, true, 16), (87, true, 1), (88, true, 2), (89, true, 2), (91, true, 2), (93, true, 4), (95, true, 2), (97, true, 4), (98, true, 1), (101, true, 2), (102, true, 2), (103, true, 2), (104, true, 14), (105, true, 2), (106, true, 2), (107, false, 4), (110, false, 14), (114, true, 23), (115, true, 2), (119, false, 37)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse62_subset r hr


end ProofLab.Erdos1011N41
