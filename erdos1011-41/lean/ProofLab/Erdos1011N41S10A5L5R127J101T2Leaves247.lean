import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse247

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf494 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse247)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (7, true, 20), (8, true, 20), (10, true, 7), (12, true, 5), (13, true, 2), (14, true, 10), (17, true, 10), (18, true, 10), (20, true, 7), (22, true, 7), (24, true, 1), (25, true, 6), (27, true, 7), (32, true, 20), (33, true, 20), (34, true, 20), (35, true, 20), (36, true, 20), (37, true, 20), (38, true, 13), (39, true, 7), (40, true, 20), (41, true, 20), (42, true, 10), (44, true, 10), (46, true, 10), (47, true, 10), (49, true, 7), (50, true, 7), (52, true, 7), (54, true, 6), (55, true, 1), (57, true, 10), (58, true, 10), (60, true, 10), (61, true, 10), (63, true, 7), (66, true, 7), (67, true, 4), (68, true, 3), (70, true, 7), (71, true, 20), (73, true, 20), (75, true, 20), (76, true, 10), (77, true, 7), (79, true, 10), (81, true, 20), (82, true, 10), (83, true, 10), (84, true, 10), (85, true, 2), (86, true, 5), (88, true, 7), (89, true, 7), (92, true, 6), (93, true, 1), (94, true, 7), (96, true, 7), (97, true, 3), (99, true, 20), (100, true, 20), (101, true, 20), (102, true, 20), (103, true, 20), (106, true, 20), (109, true, 10), (110, true, 40), (111, true, 10), (114, true, 20), (115, true, 40), (116, true, 20), (121, true, 20), (122, true, 33), (123, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse247_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf495 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse247)
    (cert := [(3, true, 42), (4, true, 42), (5, true, 42), (6, true, 42), (7, true, 42), (8, true, 42), (9, true, 42), (10, true, 8), (11, true, 8), (15, true, 21), (16, true, 21), (18, true, 21), (19, true, 8), (21, true, 8), (23, true, 8), (26, true, 8), (28, true, 42), (29, true, 42), (30, true, 42), (31, true, 42), (32, true, 42), (33, true, 42), (34, true, 42), (39, true, 8), (40, true, 42), (41, true, 42), (43, true, 21), (45, true, 21), (46, true, 21), (47, true, 21), (48, true, 8), (51, true, 8), (53, true, 8), (56, true, 8), (57, true, 21), (59, true, 21), (61, true, 21), (62, true, 8), (64, true, 4), (65, true, 4), (67, true, 8), (69, true, 8), (71, true, 42), (72, true, 42), (73, true, 21), (74, true, 42), (75, true, 21), (78, true, 8), (79, true, 42), (80, true, 21), (82, true, 21), (83, true, 21), (84, true, 21), (85, true, 8), (87, true, 8), (89, true, 6), (90, true, 2), (91, true, 2), (92, true, 6), (95, true, 8), (96, true, 8), (97, true, 13), (98, true, 42), (101, true, 42), (102, true, 42), (103, true, 42), (106, true, 42), (109, true, 21), (110, true, 105), (114, true, 42), (115, true, 84), (116, true, 42), (118, true, 168)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse247_subset r hr


end ProofLab.Erdos1011N41
