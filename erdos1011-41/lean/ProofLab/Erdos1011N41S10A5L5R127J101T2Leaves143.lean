import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse143

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf286 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse143)
    (cert := [(0, true, 84), (1, true, 84), (2, true, 84), (3, true, 84), (4, true, 280), (5, true, 84), (6, true, 364), (7, true, 84), (8, true, 84), (9, true, 42), (10, true, 42), (11, true, 36), (12, true, 60), (13, true, 12), (14, true, 84), (15, true, 126), (16, true, 42), (17, true, 84), (18, true, 42), (19, true, 84), (20, true, 12), (21, true, 84), (22, true, 84), (23, true, 12), (24, true, 72), (25, true, 24), (26, true, 12), (27, true, 84), (29, true, 84), (30, true, 364), (31, true, 1240), (32, true, 462), (33, true, 300), (36, true, 84), (37, true, 96), (39, true, 126), (40, true, 28), (41, true, 98), (42, true, 280), (43, true, 126), (44, true, 96), (45, true, 96), (46, true, 96), (48, true, 96), (49, true, 84), (50, true, 42), (51, true, 84), (52, true, 42), (53, true, 126), (54, true, 96), (55, true, 96), (56, true, 96), (58, true, 96), (59, true, 112), (60, true, 140), (61, true, 96), (62, true, 252), (63, true, 126), (64, true, 252), (65, true, 84), (66, true, 42), (69, true, 96), (70, true, 96), (71, true, 48), (72, true, 48), (74, true, 96), (75, true, 96), (77, true, 33), (78, true, 30), (79, true, 84), (80, true, 84), (81, true, 84), (82, true, 84), (83, true, 84), (84, true, 364), (85, false, 1240), (86, false, 462), (87, false, 280), (89, false, 300), (90, true, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse143_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf287 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse143)
    (cert := [(0, true, 84), (1, true, 84), (2, true, 84), (3, true, 84), (4, true, 280), (5, true, 84), (6, true, 364), (7, true, 84), (8, true, 84), (9, true, 42), (10, true, 42), (11, true, 24), (12, true, 72), (13, true, 12), (14, true, 84), (15, true, 126), (16, true, 42), (17, true, 84), (18, true, 42), (19, true, 84), (20, true, 12), (21, true, 84), (22, true, 84), (23, true, 12), (24, true, 24), (25, true, 72), (27, true, 84), (28, true, 12), (29, true, 84), (30, true, 364), (31, true, 1144), (32, true, 462), (34, true, 84), (35, true, 396), (38, true, 96), (39, true, 126), (40, true, 28), (41, true, 98), (42, true, 280), (43, true, 126), (44, true, 96), (45, true, 96), (47, true, 96), (48, true, 96), (49, true, 84), (50, true, 42), (51, true, 84), (52, true, 42), (53, true, 126), (54, true, 96), (55, true, 96), (57, true, 96), (58, true, 96), (59, true, 112), (60, true, 140), (61, true, 96), (62, true, 252), (63, true, 126), (64, true, 252), (65, true, 84), (66, true, 42), (67, true, 60), (68, true, 36), (70, true, 96), (73, true, 96), (74, true, 96), (76, true, 96), (77, true, 33), (78, true, 30), (79, true, 84), (80, true, 84), (81, true, 84), (82, true, 84), (83, true, 84), (84, true, 364), (85, false, 1144), (86, false, 462), (87, false, 280), (89, true, 84), (90, false, 396)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse143_subset r hr


end ProofLab.Erdos1011N41
