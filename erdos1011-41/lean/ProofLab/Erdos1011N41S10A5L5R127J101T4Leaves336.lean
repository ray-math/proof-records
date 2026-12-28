import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse336

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf672 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse336)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (10, true, 2), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 2), (16, true, 2), (17, true, 2), (19, true, 2), (22, true, 18), (23, true, 8), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 1), (32, true, 6), (34, true, 1), (35, true, 2), (36, true, 4), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 1), (42, true, 1), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (49, true, 1), (50, true, 1), (51, true, 1), (52, true, 2), (53, true, 1), (54, true, 2), (56, true, 3), (57, true, 2), (58, true, 2), (61, true, 2), (63, true, 2), (65, true, 2), (66, true, 1), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (73, false, 18), (74, true, 8), (75, true, 2), (76, true, 6), (77, true, 5), (78, true, 1), (80, true, 2), (81, true, 2), (82, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse336_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf673 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse336)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 14), (9, true, 8), (10, true, 6), (11, true, 11), (12, true, 11), (13, true, 11), (15, true, 14), (16, true, 14), (17, true, 8), (18, true, 6), (20, true, 4), (21, true, 10), (22, true, 118), (23, true, 22), (24, true, 22), (25, true, 22), (26, true, 22), (28, true, 22), (29, true, 22), (30, true, 14), (31, true, 11), (33, true, 22), (34, true, 11), (35, true, 22), (37, true, 14), (38, true, 14), (39, true, 14), (40, true, 14), (41, true, 11), (42, true, 11), (43, true, 22), (44, true, 14), (45, true, 14), (46, true, 14), (48, true, 14), (49, true, 11), (50, true, 11), (51, true, 11), (52, true, 14), (53, true, 11), (54, true, 22), (55, true, 22), (56, true, 11), (57, true, 14), (59, true, 2), (60, true, 12), (61, true, 14), (62, true, 2), (63, true, 12), (64, true, 6), (65, true, 8), (66, true, 3), (67, true, 8), (68, true, 22), (69, true, 22), (70, true, 22), (71, true, 22), (73, false, 118), (74, true, 22), (75, true, 22), (76, true, 44), (77, true, 11), (78, true, 11), (80, true, 22), (81, true, 22), (82, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse336_subset r hr


end ProofLab.Erdos1011N41
