import ProofLab.Erdos1011N41S10A5L5R127J101T6Sparse18

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse18)
    (cert := [(2, true, 14), (3, true, 10), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 4), (12, true, 14), (13, true, 14), (14, true, 14), (15, true, 14), (17, true, 14), (18, true, 28), (20, true, 14), (22, true, 14), (23, true, 14), (24, true, 1), (25, true, 4), (26, true, 14), (28, true, 5), (29, true, 14), (31, true, 5), (33, true, 28), (35, true, 14), (36, true, 14), (39, true, 28), (42, true, 28), (43, true, 14), (44, true, 294), (47, true, 196), (49, true, 28), (51, true, 19), (53, true, 19), (54, true, 12), (55, true, 7), (56, true, 182), (57, true, 28), (59, true, 28), (61, true, 28), (63, true, 28), (65, true, 13), (66, true, 6), (67, true, 14), (68, true, 5), (69, true, 14), (70, true, 2), (71, true, 3), (72, true, 28), (74, true, 28), (76, true, 14), (78, true, 14), (79, true, 28), (84, true, 47), (87, true, 28), (90, true, 47), (92, true, 10), (95, true, 47), (97, true, 10), (98, true, 28), (100, true, 28), (102, true, 14), (103, true, 14), (105, true, 28), (107, true, 28), (109, true, 5), (110, true, 9), (111, true, 14), (112, true, 14), (115, true, 14), (116, true, 14), (118, true, 14), (120, false, 182), (121, false, 294), (122, true, 196)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse18_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse18)
    (cert := [(0, true, 7), (1, true, 7), (4, true, 2), (5, true, 2), (9, true, 5), (10, true, 5), (11, true, 2), (12, true, 5), (14, true, 7), (15, true, 2), (16, true, 5), (17, true, 1), (18, true, 1), (19, true, 7), (20, true, 7), (21, true, 1), (23, true, 4), (27, true, 3), (28, true, 1), (30, true, 3), (31, true, 1), (32, true, 3), (34, true, 5), (35, true, 1), (37, true, 7), (38, true, 7), (40, true, 1), (41, true, 2), (42, true, 6), (43, true, 7), (45, true, 7), (46, true, 46), (48, true, 64), (50, true, 8), (51, true, 4), (52, true, 2), (53, true, 2), (54, true, 4), (58, true, 8), (60, true, 8), (62, true, 8), (64, true, 8), (66, true, 4), (67, true, 4), (69, true, 4), (73, true, 8), (75, true, 8), (77, true, 8), (80, true, 8), (81, true, 3), (82, true, 7), (83, true, 2), (85, true, 7), (86, true, 1), (88, true, 7), (89, true, 3), (90, true, 1), (91, true, 1), (93, true, 7), (94, true, 3), (96, true, 2), (99, true, 8), (101, true, 8), (104, true, 8), (106, true, 8), (108, true, 8), (110, true, 4), (111, true, 7), (112, true, 7), (113, true, 5), (114, true, 7), (115, true, 7), (116, true, 7), (118, true, 7), (121, true, 7), (122, false, 46), (123, false, 64)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse18_subset r hr


end ProofLab.Erdos1011N41
