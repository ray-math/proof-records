import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse58

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf116 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse58)
    (cert := [(1, true, 6), (4, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (11, true, 6), (12, true, 6), (14, true, 3), (16, true, 3), (17, true, 6), (19, true, 6), (20, true, 4), (21, true, 8), (22, true, 12), (24, true, 3), (26, true, 3), (28, true, 3), (29, true, 3), (31, true, 3), (32, true, 3), (33, true, 3), (34, true, 6), (35, true, 99), (37, true, 3), (39, true, 12), (40, true, 12), (41, true, 12), (44, true, 3), (46, true, 3), (48, true, 3), (50, true, 3), (52, true, 15), (53, true, 12), (55, true, 12), (56, true, 6), (57, true, 6), (58, true, 3), (59, true, 3), (61, true, 3), (62, true, 3), (63, true, 15), (64, true, 8), (65, true, 14), (66, true, 2), (69, true, 3), (70, true, 14), (71, true, 6), (72, true, 2), (73, true, 2), (75, true, 8), (76, true, 14), (77, true, 4), (78, true, 2), (79, true, 24), (82, true, 12), (84, true, 3), (85, true, 3), (88, true, 15), (90, true, 6), (91, true, 105), (93, true, 3), (94, true, 3), (96, true, 15), (98, true, 3), (99, true, 15), (100, true, 3), (101, true, 3), (103, true, 6), (104, true, 6), (105, true, 99), (106, true, 6), (107, true, 6), (108, false, 15), (111, false, 99), (115, true, 111), (117, true, 6), (119, true, 6), (120, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse58_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf117 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse58)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (13, true, 2), (15, true, 2), (18, true, 1), (20, true, 1), (23, true, 1), (24, true, 2), (25, true, 2), (27, true, 2), (30, true, 2), (31, true, 4), (35, true, 14), (36, true, 2), (38, true, 1), (40, true, 1), (42, true, 1), (43, true, 2), (45, true, 2), (47, true, 2), (49, true, 2), (51, true, 4), (53, true, 1), (54, true, 1), (56, true, 1), (58, true, 2), (59, true, 2), (60, true, 2), (62, true, 2), (63, true, 4), (65, true, 1), (67, true, 2), (68, true, 2), (71, true, 1), (73, true, 1), (74, true, 1), (80, true, 2), (81, true, 1), (83, true, 2), (86, true, 2), (87, true, 4), (89, true, 2), (90, true, 2), (91, true, 16), (92, true, 2), (94, true, 2), (95, true, 4), (97, true, 2), (99, true, 4), (102, true, 1), (104, true, 2), (105, true, 16), (106, true, 2), (107, true, 2), (108, false, 4), (111, false, 14), (115, true, 20), (119, true, 2), (120, true, 2), (121, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse58_subset r hr


end ProofLab.Erdos1011N41
