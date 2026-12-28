import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse54

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf108 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse54)
    (cert := [(2, true, 21), (5, true, 21), (9, true, 21), (11, true, 21), (12, true, 21), (13, true, 21), (14, true, 21), (16, true, 6), (18, true, 6), (19, true, 21), (21, true, 21), (22, true, 14), (23, true, 28), (24, true, 42), (27, true, 6), (28, true, 6), (29, true, 6), (32, true, 6), (33, true, 9), (34, true, 21), (35, true, 9), (36, true, 9), (37, true, 267), (39, true, 6), (40, true, 42), (41, true, 42), (43, true, 42), (46, true, 6), (48, true, 6), (49, true, 6), (51, true, 6), (53, true, 48), (55, true, 42), (57, true, 42), (58, true, 21), (59, true, 21), (62, true, 6), (64, true, 6), (66, true, 6), (67, true, 6), (68, true, 9), (69, true, 36), (70, true, 3), (71, true, 28), (72, true, 49), (73, true, 7), (76, true, 6), (77, true, 49), (78, true, 21), (79, true, 7), (80, true, 7), (81, true, 28), (82, true, 49), (83, true, 14), (84, true, 7), (85, true, 84), (89, true, 21), (90, true, 21), (92, true, 6), (94, true, 6), (96, true, 48), (97, true, 21), (98, true, 21), (99, true, 288), (100, true, 6), (102, true, 6), (104, true, 48), (105, true, 6), (107, true, 48), (108, true, 6), (109, true, 15), (111, true, 21), (112, true, 21), (113, true, 267), (114, true, 21), (115, true, 21), (116, false, 48), (119, false, 267), (123, true, 330), (126, true, 21), (127, true, 21), (128, false, 168)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse54_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf109 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse54)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 2), (3, true, 2), (4, true, 1), (6, true, 1), (7, true, 1), (8, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (20, true, 1), (22, true, 1), (25, true, 1), (26, true, 2), (28, true, 2), (30, true, 2), (31, true, 2), (33, true, 4), (38, true, 2), (40, true, 1), (42, true, 1), (44, true, 1), (45, true, 2), (47, true, 2), (49, true, 2), (50, true, 2), (52, true, 4), (54, true, 1), (56, true, 1), (60, true, 1), (61, true, 2), (63, true, 2), (65, true, 2), (67, true, 2), (68, true, 4), (73, true, 1), (74, true, 2), (75, true, 2), (77, true, 2), (78, true, 1), (86, true, 1), (87, true, 1), (88, true, 1), (91, true, 2), (93, true, 2), (95, true, 4), (97, true, 2), (98, true, 2), (100, true, 2), (101, true, 2), (103, true, 4), (105, true, 2), (106, true, 4), (110, true, 1), (112, true, 2), (113, true, 2), (114, true, 2), (115, true, 2), (116, false, 4), (123, true, 4), (126, true, 2), (127, true, 2), (128, true, 2), (129, false, 36), (130, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse54_subset r hr


end ProofLab.Erdos1011N41
