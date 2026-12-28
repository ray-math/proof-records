import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse170

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf340 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1592, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1556, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1592, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1556, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse170)
    (cert := [(12, true, 10), (16, true, 3), (17, true, 3), (18, true, 4), (19, true, 5), (20, true, 5), (21, true, 3), (22, true, 3), (23, true, 4), (24, true, 3), (25, true, 3), (33, true, 10), (36, true, 100), (39, true, 10), (40, true, 10), (42, true, 10), (48, true, 10), (49, true, 5), (50, true, 5), (51, true, 10), (59, true, 20), (61, true, 5), (63, true, 25), (66, true, 10), (68, true, 20), (69, true, 10), (77, true, 5), (87, false, 10), (98, false, 100)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse170_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf341 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1592, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1556, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1592, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1556, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse170)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 72), (3, true, 10), (4, true, 10), (5, true, 8), (6, true, 10), (7, true, 2), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (13, true, 8), (14, true, 2), (15, true, 6), (16, true, 10), (19, true, 10), (22, true, 10), (26, true, 8), (27, true, 8), (28, true, 2), (29, true, 2), (30, true, 4), (31, true, 8), (32, true, 82), (34, true, 70), (35, true, 8), (37, true, 52), (38, true, 62), (40, true, 10), (41, true, 10), (43, true, 8), (44, true, 8), (45, true, 8), (46, true, 8), (47, true, 10), (49, true, 10), (51, true, 10), (52, true, 8), (53, true, 4), (54, true, 2), (55, true, 2), (56, true, 8), (57, true, 8), (58, true, 20), (60, true, 8), (62, true, 10), (64, true, 10), (65, true, 10), (67, true, 10), (68, true, 10), (69, true, 10), (70, true, 8), (71, true, 8), (72, true, 8), (73, true, 8), (74, true, 8), (75, true, 3), (76, true, 2), (78, true, 10), (79, true, 10), (80, true, 2), (81, true, 10), (82, true, 10), (84, false, 82), (86, false, 70), (98, true, 52), (99, false, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse170_subset r hr


end ProofLab.Erdos1011N41
