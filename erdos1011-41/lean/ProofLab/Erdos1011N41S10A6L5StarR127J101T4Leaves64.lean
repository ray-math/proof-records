import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse64

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf128 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse64)
    (cert := [(1, true, 36), (4, true, 36), (7, true, 36), (8, true, 36), (10, true, 36), (11, true, 36), (12, true, 36), (14, true, 15), (15, true, 6), (17, true, 9), (18, true, 16), (20, true, 20), (21, true, 16), (22, true, 20), (23, true, 36), (25, true, 15), (27, true, 15), (29, true, 15), (30, true, 15), (32, true, 9), (33, true, 6), (34, true, 36), (35, true, 369), (37, true, 15), (39, true, 36), (40, true, 36), (41, true, 36), (44, true, 15), (46, true, 15), (48, true, 15), (50, true, 15), (52, true, 51), (53, true, 36), (55, true, 36), (56, true, 36), (57, true, 15), (58, true, 15), (60, true, 15), (61, true, 15), (62, true, 51), (63, true, 24), (64, true, 40), (65, true, 4), (67, true, 4), (69, true, 15), (70, true, 40), (71, true, 24), (72, true, 4), (73, true, 4), (75, true, 4), (76, true, 40), (77, true, 72), (80, true, 36), (82, true, 3), (83, true, 12), (84, true, 15), (87, true, 51), (88, true, 36), (89, true, 36), (90, true, 405), (91, true, 12), (92, true, 3), (93, true, 15), (95, true, 51), (97, true, 15), (98, true, 51), (99, true, 15), (100, true, 3), (102, true, 36), (103, true, 36), (104, true, 369), (105, true, 36), (106, true, 36), (107, false, 51), (110, false, 369), (114, true, 477), (115, true, 36), (117, false, 36), (118, true, 36), (119, false, 180)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse64_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf129 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse64)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (13, true, 2), (16, true, 2), (19, true, 1), (21, true, 1), (24, true, 1), (25, true, 2), (26, true, 2), (28, true, 2), (31, true, 2), (32, true, 4), (35, true, 14), (36, true, 2), (38, true, 1), (40, true, 1), (42, true, 1), (43, true, 2), (45, true, 2), (47, true, 2), (49, true, 2), (51, true, 4), (53, true, 1), (54, true, 1), (56, true, 1), (57, true, 2), (58, true, 2), (59, true, 2), (61, true, 2), (62, true, 4), (64, true, 1), (66, true, 2), (68, true, 2), (71, true, 1), (73, true, 1), (74, true, 1), (78, true, 2), (79, true, 1), (81, true, 2), (85, true, 2), (86, true, 4), (88, true, 2), (89, true, 2), (90, true, 16), (91, true, 2), (93, true, 2), (94, true, 4), (96, true, 2), (98, true, 4), (101, true, 1), (103, true, 2), (104, true, 16), (105, true, 2), (106, true, 2), (107, false, 4), (110, false, 14), (114, true, 20), (118, true, 2), (119, true, 2), (120, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse64_subset r hr


end ProofLab.Erdos1011N41
