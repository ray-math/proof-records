import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse333

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf666 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse333)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (8, true, 2), (10, true, 2), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 10), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 14), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 1), (32, true, 2), (33, true, 2), (34, true, 2), (36, true, 2), (38, true, 2), (40, true, 2), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 2), (46, true, 2), (47, true, 2), (49, true, 2), (50, true, 2), (51, true, 1), (52, true, 2), (53, true, 2), (54, true, 1), (55, true, 1), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (61, true, 2), (64, true, 2), (65, true, 1), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (73, false, 10), (74, true, 2), (75, true, 2), (77, true, 2), (79, true, 2), (80, true, 3), (81, true, 1), (82, true, 2), (83, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse333_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf667 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse333)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 4), (7, true, 8), (8, true, 2), (9, true, 6), (10, true, 8), (11, true, 11), (12, true, 11), (13, true, 11), (14, true, 14), (15, true, 4), (16, true, 2), (17, true, 8), (18, true, 14), (19, true, 14), (20, true, 118), (21, true, 22), (22, true, 22), (23, true, 22), (25, true, 22), (26, true, 14), (28, true, 22), (29, true, 22), (30, true, 22), (31, true, 11), (32, true, 22), (33, true, 22), (34, true, 14), (35, true, 14), (37, true, 14), (39, true, 14), (41, true, 11), (42, true, 11), (43, true, 11), (44, true, 14), (45, true, 14), (47, true, 14), (48, true, 14), (50, true, 22), (51, true, 11), (52, true, 14), (53, true, 22), (54, true, 11), (55, true, 11), (56, true, 22), (57, true, 14), (58, true, 14), (59, true, 14), (60, true, 14), (62, true, 8), (63, true, 6), (65, true, 3), (66, true, 8), (67, true, 22), (68, true, 22), (69, true, 22), (70, true, 22), (71, true, 22), (73, false, 118), (74, true, 22), (75, true, 22), (77, true, 22), (79, true, 22), (80, true, 33), (81, true, 11), (82, true, 22), (83, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse333_subset r hr


end ProofLab.Erdos1011N41
