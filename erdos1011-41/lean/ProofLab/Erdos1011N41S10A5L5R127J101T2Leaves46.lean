import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse46

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf92 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse46)
    (cert := [(7, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (26, true, 8), (27, true, 2), (31, true, 14), (32, true, 2), (35, true, 2), (37, true, 6), (46, true, 2), (48, true, 2), (50, true, 2), (55, true, 10), (57, true, 4), (59, true, 4), (61, true, 2), (62, true, 4), (65, true, 2), (72, true, 1), (81, true, 8), (82, false, 2), (84, true, 14), (86, false, 10), (88, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse46_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf93 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse46)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 10), (8, true, 14), (9, true, 2), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 14), (14, true, 14), (16, true, 14), (17, true, 14), (18, true, 4), (19, true, 2), (20, true, 4), (21, true, 4), (22, true, 14), (23, true, 14), (24, true, 122), (25, true, 52), (27, true, 10), (28, true, 56), (29, true, 24), (30, true, 14), (31, true, 131), (32, true, 14), (33, true, 4), (34, true, 4), (35, true, 6), (36, true, 4), (38, true, 4), (39, true, 14), (40, true, 52), (41, true, 14), (42, true, 14), (43, true, 14), (44, true, 14), (45, true, 4), (46, true, 10), (47, true, 4), (48, true, 10), (49, true, 4), (50, true, 10), (51, true, 14), (52, true, 14), (53, true, 14), (54, true, 14), (55, true, 81), (56, true, 28), (58, true, 14), (60, true, 28), (61, true, 14), (63, true, 1), (64, true, 27), (65, true, 14), (66, true, 14), (67, true, 14), (68, true, 14), (69, true, 14), (70, true, 14), (71, true, 7), (73, true, 4), (74, true, 4), (75, true, 4), (76, true, 4), (77, false, 122), (78, false, 52), (79, true, 56), (82, false, 10), (83, false, 24), (84, true, 131), (85, true, 4), (86, false, 81), (88, true, 4), (89, false, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse46_subset r hr


end ProofLab.Erdos1011N41
