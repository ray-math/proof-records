import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse45

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf90 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse45)
    (cert := [(2, true, 10), (3, true, 72), (4, true, 10), (6, true, 10), (7, true, 8), (8, true, 10), (11, true, 10), (12, true, 2), (13, true, 10), (16, true, 10), (17, true, 10), (21, true, 8), (22, true, 4), (23, true, 2), (24, true, 2), (25, true, 10), (27, true, 10), (29, true, 10), (30, true, 8), (31, true, 6), (32, true, 2), (33, true, 8), (34, true, 8), (35, true, 126), (36, true, 22), (38, true, 10), (39, true, 14), (40, true, 8), (41, true, 52), (42, true, 62), (46, true, 10), (48, true, 10), (49, true, 8), (50, true, 8), (51, true, 8), (52, true, 8), (53, true, 10), (55, true, 10), (57, true, 10), (58, true, 8), (59, true, 8), (60, true, 8), (61, true, 8), (62, true, 20), (64, true, 8), (66, true, 20), (67, true, 10), (69, true, 10), (70, true, 10), (71, true, 10), (72, true, 8), (73, true, 8), (74, true, 8), (75, true, 8), (76, true, 8), (77, true, 3), (78, true, 2), (79, true, 10), (80, true, 10), (81, true, 10), (82, true, 2), (83, true, 10), (84, true, 10), (85, false, 126), (86, false, 22), (87, true, 10), (91, false, 14), (92, true, 52), (94, false, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse45_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf91 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse45)
    (cert := [(0, true, 10), (1, true, 8), (5, true, 10), (6, true, 82), (9, true, 2), (10, true, 10), (13, true, 10), (14, true, 10), (15, true, 82), (16, true, 8), (18, true, 2), (19, true, 10), (20, true, 8), (22, true, 4), (23, true, 2), (24, true, 2), (26, true, 10), (27, true, 10), (28, true, 2), (29, true, 8), (30, true, 8), (31, true, 6), (32, true, 2), (33, true, 8), (34, true, 8), (35, true, 54), (36, true, 104), (37, true, 12), (38, true, 10), (39, true, 14), (40, true, 8), (41, true, 82), (43, true, 64), (44, true, 94), (45, true, 10), (47, true, 72), (48, true, 10), (49, true, 8), (50, true, 8), (51, true, 8), (52, true, 8), (54, true, 10), (55, true, 10), (56, true, 10), (58, true, 8), (59, true, 8), (60, true, 8), (61, true, 8), (62, true, 18), (63, true, 2), (64, true, 8), (65, true, 20), (68, true, 10), (69, true, 8), (70, true, 12), (71, true, 10), (72, true, 8), (73, true, 8), (74, true, 8), (75, true, 8), (76, true, 8), (77, true, 3), (78, true, 2), (79, true, 2), (80, true, 10), (81, true, 10), (82, true, 10), (83, true, 10), (84, true, 10), (85, false, 54), (86, false, 104), (87, true, 10), (90, false, 12), (91, false, 14), (92, true, 82), (93, false, 72), (94, true, 148)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse45_subset r hr


end ProofLab.Erdos1011N41
