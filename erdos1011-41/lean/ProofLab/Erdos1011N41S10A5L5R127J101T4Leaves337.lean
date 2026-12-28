import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse337

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf674 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1272, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1272, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse337)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (12, true, 2), (13, true, 1), (14, true, 1), (15, true, 1), (18, true, 2), (19, true, 2), (21, true, 2), (22, true, 2), (23, true, 14), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 1), (28, true, 10), (30, true, 2), (31, true, 1), (32, true, 1), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (38, true, 2), (40, true, 2), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 2), (45, true, 2), (47, true, 2), (48, true, 2), (51, true, 2), (52, true, 2), (53, true, 1), (54, true, 2), (55, true, 1), (56, true, 2), (57, true, 2), (58, true, 1), (59, true, 2), (60, true, 2), (61, true, 2), (63, true, 2), (65, true, 2), (66, true, 1), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 2), (74, false, 14), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 3), (79, true, 2), (80, true, 1), (81, false, 2), (82, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse337_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf675 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1272, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1272, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse337)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 6), (9, true, 8), (10, true, 4), (11, true, 2), (12, true, 8), (13, true, 11), (14, true, 11), (15, true, 11), (16, true, 10), (17, true, 4), (19, true, 14), (20, true, 6), (21, true, 8), (22, true, 14), (23, true, 118), (24, true, 22), (25, true, 22), (26, true, 22), (27, true, 11), (29, true, 22), (30, true, 14), (31, true, 11), (32, true, 11), (33, true, 22), (34, true, 22), (35, true, 14), (36, true, 14), (37, true, 14), (39, true, 14), (41, true, 11), (42, true, 11), (43, true, 11), (44, true, 22), (45, true, 14), (46, true, 14), (48, true, 14), (49, true, 8), (50, true, 6), (52, true, 22), (53, true, 11), (54, true, 14), (55, true, 11), (56, true, 22), (57, true, 22), (58, true, 11), (59, true, 14), (60, true, 14), (61, true, 14), (62, true, 14), (64, true, 14), (66, true, 3), (67, true, 8), (68, true, 22), (69, true, 22), (70, true, 22), (71, true, 22), (72, true, 22), (74, false, 118), (75, true, 22), (76, true, 22), (77, true, 22), (78, true, 33), (79, true, 22), (80, true, 11), (81, false, 22), (82, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse337_subset r hr


end ProofLab.Erdos1011N41
