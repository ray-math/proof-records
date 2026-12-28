import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse209

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf418 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse209)
    (cert := [(0, true, 38), (1, true, 38), (3, true, 114), (4, true, 38), (5, true, 38), (6, true, 20), (7, true, 18), (9, true, 38), (10, true, 38), (12, true, 34), (14, true, 32), (15, true, 76), (16, true, 10), (18, true, 6), (19, true, 4), (20, true, 76), (21, true, 38), (23, true, 94), (24, true, 20), (26, true, 38), (27, true, 38), (28, true, 38), (29, true, 2), (30, true, 8), (32, true, 4), (33, true, 6), (35, true, 4), (36, true, 6), (38, true, 2), (39, true, 8), (41, true, 38), (42, true, 38), (43, true, 38), (44, true, 76), (46, true, 4), (47, true, 6), (48, true, 38), (49, true, 38), (50, true, 38), (52, true, 114), (53, true, 76), (55, true, 38), (56, true, 76), (57, true, 10), (59, true, 10), (61, true, 10), (63, true, 10), (65, true, 1282), (68, true, 114), (71, true, 114), (73, true, 114), (74, true, 10), (76, true, 10), (78, true, 10), (80, true, 10), (84, true, 228), (85, true, 10), (88, true, 228), (90, true, 114), (92, true, 228), (94, true, 114), (95, true, 10), (97, true, 10), (99, true, 10), (101, true, 10), (103, true, 10), (105, true, 10), (106, true, 47), (107, true, 38), (108, true, 38), (109, true, 38), (110, true, 38), (111, true, 38), (113, true, 38), (116, false, 76), (117, true, 114), (119, false, 1282)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse209_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf419 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse209)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 7), (7, true, 7), (8, true, 7), (9, true, 14), (10, true, 14), (11, true, 12), (13, true, 14), (17, true, 2), (19, true, 2), (22, true, 14), (25, true, 14), (28, true, 14), (31, true, 2), (34, true, 2), (37, true, 2), (40, true, 2), (41, true, 14), (42, true, 14), (43, true, 14), (44, true, 14), (45, true, 14), (46, true, 2), (48, true, 14), (50, true, 211), (51, true, 7), (52, true, 7), (54, true, 14), (58, true, 2), (60, true, 2), (62, true, 2), (64, true, 2), (66, true, 211), (67, true, 14), (69, true, 7), (70, true, 7), (72, true, 14), (75, true, 2), (77, true, 2), (79, true, 2), (81, true, 2), (82, true, 197), (83, true, 28), (86, true, 2), (87, true, 28), (89, true, 14), (91, true, 28), (93, true, 14), (96, true, 2), (98, true, 2), (100, true, 2), (102, true, 2), (104, true, 2), (105, true, 2), (106, true, 5), (107, true, 14), (108, true, 14), (109, true, 14), (110, true, 14), (111, true, 14), (113, true, 14), (114, true, 211), (117, true, 42), (118, false, 197), (119, true, 211)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse209_subset r hr


end ProofLab.Erdos1011N41
