import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse134

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf268 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse134)
    (cert := [(0, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (6, true, 14), (7, true, 14), (11, true, 14), (12, true, 8), (14, true, 2), (16, true, 6), (17, true, 7), (21, true, 7), (22, true, 7), (24, true, 8), (28, true, 8), (30, true, 8), (31, true, 8), (32, true, 4), (33, true, 6), (34, true, 6), (35, true, 6), (38, true, 80), (39, true, 14), (43, true, 14), (44, true, 144), (47, true, 8), (49, true, 7), (51, true, 7), (54, true, 7), (55, true, 14), (56, true, 14), (57, true, 7), (58, true, 14), (59, true, 7), (62, true, 8), (63, true, 8), (64, true, 14), (65, true, 14), (66, true, 238), (67, true, 8), (69, true, 8), (71, true, 22), (73, true, 7), (74, true, 7), (75, true, 7), (78, true, 8), (79, true, 2), (80, true, 6), (82, true, 8), (84, true, 8), (85, true, 22), (87, true, 14), (89, true, 7), (90, true, 8), (92, true, 7), (93, true, 7), (94, true, 7), (97, true, 7), (99, true, 14), (101, true, 8), (103, true, 8), (105, true, 22), (106, true, 8), (107, true, 8), (108, true, 22), (109, true, 8), (111, true, 22), (113, true, 22), (115, true, 4), (116, true, 3), (117, true, 94), (118, true, 14), (119, true, 14), (120, true, 158), (123, false, 80), (126, false, 144), (127, true, 266), (129, true, 14), (131, true, 56), (132, true, 14), (133, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse134_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf269 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse134)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (5, true, 1), (6, true, 1), (7, true, 10), (8, true, 1), (9, true, 1), (10, true, 1), (13, true, 2), (14, true, 1), (15, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 1), (25, true, 2), (26, true, 1), (27, true, 1), (29, true, 2), (31, true, 2), (35, true, 4), (36, true, 9), (37, true, 9), (38, true, 23), (40, true, 27), (41, true, 1), (42, true, 8), (45, true, 31), (46, true, 51), (48, true, 2), (49, true, 1), (50, true, 1), (52, true, 2), (53, true, 2), (60, true, 12), (61, true, 2), (63, true, 2), (67, true, 2), (68, true, 2), (70, true, 4), (72, true, 1), (73, true, 1), (74, true, 2), (76, true, 2), (77, true, 2), (79, true, 2), (81, true, 2), (83, true, 2), (86, true, 4), (88, true, 4), (91, true, 2), (95, true, 4), (96, true, 2), (98, true, 4), (100, true, 2), (101, true, 2), (102, true, 2), (104, true, 4), (106, true, 2), (107, true, 2), (108, true, 4), (110, true, 4), (112, true, 4), (114, true, 1), (117, true, 24), (118, true, 1), (119, true, 28), (120, true, 1), (121, true, 1), (123, false, 23), (124, false, 27), (125, true, 9), (126, true, 82), (127, false, 2), (128, false, 9), (129, false, 9), (130, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse134_subset r hr


end ProofLab.Erdos1011N41
