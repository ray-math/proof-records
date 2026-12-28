import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse296

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf592 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse296)
    (cert := [(0, true, 3), (3, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (8, true, 3), (9, true, 3), (11, true, 3), (12, true, 1), (15, true, 3), (16, true, 1), (17, true, 3), (18, true, 1), (20, true, 3), (21, true, 1), (26, true, 1), (27, true, 3), (28, true, 3), (30, true, 1), (32, true, 3), (33, true, 4), (35, true, 3), (36, true, 3), (37, true, 1), (38, true, 3), (40, true, 3), (41, true, 1), (43, true, 2), (45, true, 2), (46, true, 3), (47, true, 3), (48, true, 3), (49, true, 3), (52, true, 3), (56, true, 3), (57, true, 1), (58, true, 59), (62, true, 4), (64, true, 4), (66, true, 4), (72, true, 4), (75, true, 8), (80, true, 8), (81, true, 4), (84, true, 8), (85, true, 4), (88, true, 1), (90, true, 3), (93, true, 1), (95, true, 3), (98, true, 4), (100, true, 4), (101, true, 2), (103, true, 3), (105, true, 3), (106, true, 4), (107, true, 3), (111, false, 1), (113, true, 2), (114, true, 7), (117, true, 7), (118, true, 3), (119, true, 6), (120, true, 3), (121, true, 3), (122, false, 59)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse296_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf593 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse296)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (13, true, 2), (14, true, 2), (15, true, 1), (17, true, 1), (19, true, 1), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 4), (29, true, 40), (30, true, 38), (31, true, 2), (34, true, 2), (35, true, 2), (36, true, 20), (39, true, 1), (42, true, 1), (43, true, 2), (44, true, 1), (45, true, 1), (47, true, 1), (49, true, 2), (50, true, 2), (51, true, 2), (53, true, 2), (54, true, 2), (55, true, 2), (57, true, 4), (59, true, 20), (60, true, 18), (61, true, 1), (63, true, 1), (65, true, 1), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 4), (73, true, 2), (74, true, 1), (76, true, 2), (77, true, 1), (78, true, 1), (79, true, 1), (82, true, 1), (83, true, 2), (86, true, 2), (87, true, 2), (89, true, 4), (91, true, 2), (92, true, 2), (94, true, 4), (96, true, 2), (97, true, 4), (99, true, 4), (102, true, 1), (104, true, 2), (105, true, 2), (106, true, 40), (107, true, 2), (108, true, 2), (110, true, 40), (111, false, 38), (112, true, 2), (114, true, 4), (119, true, 22), (120, true, 4), (122, true, 20), (123, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse296_subset r hr


end ProofLab.Erdos1011N41
