import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse51

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf102 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse51)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 10), (5, true, 2), (6, true, 10), (7, true, 2), (8, true, 2), (11, true, 2), (12, true, 2), (14, true, 2), (16, true, 2), (20, true, 2), (21, true, 2), (24, true, 2), (26, true, 2), (28, true, 2), (29, true, 16), (30, true, 18), (33, true, 2), (35, true, 2), (36, true, 10), (37, true, 2), (38, true, 2), (39, true, 10), (40, true, 2), (42, true, 2), (44, true, 8), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (58, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 4), (69, true, 2), (70, true, 4), (73, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (84, true, 2), (85, true, 1), (86, true, 2), (87, true, 2), (88, true, 2), (89, true, 2), (90, true, 2), (91, false, 16), (92, false, 18), (93, true, 2), (98, false, 8), (99, true, 14), (100, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse51_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf103 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse51)
    (cert := [(0, true, 7), (2, true, 7), (3, true, 22), (4, true, 7), (5, true, 7), (7, true, 7), (8, true, 7), (9, true, 1), (10, true, 7), (11, true, 1), (12, true, 5), (13, true, 3), (15, true, 8), (17, true, 1), (18, true, 7), (19, true, 8), (21, true, 7), (22, true, 1), (23, true, 2), (24, true, 6), (25, true, 6), (26, true, 2), (27, true, 1), (28, true, 7), (29, true, 65), (30, true, 33), (31, true, 25), (32, true, 1), (33, true, 7), (34, true, 7), (38, true, 8), (41, true, 8), (43, true, 8), (45, true, 7), (46, true, 15), (47, true, 7), (48, true, 14), (49, true, 24), (50, true, 17), (52, true, 8), (53, true, 8), (54, true, 8), (55, true, 8), (57, true, 8), (58, true, 8), (59, true, 15), (60, true, 7), (61, true, 1), (62, true, 8), (63, true, 8), (64, true, 8), (65, true, 8), (67, true, 14), (68, true, 2), (69, true, 8), (71, true, 13), (72, true, 3), (74, true, 8), (75, true, 16), (78, true, 8), (79, true, 8), (80, true, 8), (81, true, 8), (82, true, 8), (83, true, 1), (84, true, 7), (85, true, 4), (86, true, 7), (87, true, 7), (89, true, 7), (90, true, 7), (91, false, 65), (92, false, 33), (93, true, 7), (95, true, 25), (96, false, 1), (97, true, 7), (98, true, 67), (99, false, 15), (100, false, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse51_subset r hr


end ProofLab.Erdos1011N41
