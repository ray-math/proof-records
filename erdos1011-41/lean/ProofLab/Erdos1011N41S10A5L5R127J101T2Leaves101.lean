import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse101

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf202 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse101)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 6), (14, true, 10), (16, true, 4), (17, true, 4), (20, true, 10), (22, true, 10), (23, true, 10), (26, true, 4), (28, true, 4), (30, true, 4), (33, true, 4), (34, true, 30), (35, true, 10), (36, true, 4), (37, true, 152), (38, true, 10), (39, true, 10), (40, true, 10), (42, true, 10), (43, true, 10), (44, true, 10), (45, true, 4), (46, true, 4), (47, true, 4), (48, true, 4), (49, true, 152), (51, true, 10), (52, true, 10), (53, true, 10), (55, true, 4), (56, true, 4), (57, true, 4), (58, true, 2), (59, true, 2), (60, true, 142), (63, true, 20), (64, true, 4), (65, true, 20), (68, true, 10), (71, true, 20), (72, true, 10), (73, true, 4), (74, true, 4), (75, true, 4), (77, true, 4), (79, true, 4), (81, true, 4), (82, true, 1), (84, true, 10), (85, true, 10), (87, true, 10), (88, true, 10), (89, false, 30), (90, true, 10), (93, true, 152), (95, true, 20), (96, false, 142), (97, true, 10), (98, true, 152)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse101_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf203 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse101)
    (cert := [(1, true, 10), (2, true, 10), (4, true, 10), (5, true, 6), (6, true, 10), (7, true, 10), (8, true, 4), (9, true, 10), (11, true, 10), (12, true, 10), (15, true, 6), (18, true, 6), (19, true, 10), (21, true, 10), (23, true, 10), (24, true, 4), (25, true, 2), (27, true, 6), (29, true, 6), (31, true, 2), (32, true, 4), (34, true, 50), (35, true, 10), (36, true, 6), (37, true, 10), (38, true, 10), (39, true, 10), (40, true, 10), (41, true, 64), (43, true, 10), (45, true, 6), (46, true, 6), (47, true, 6), (48, true, 6), (50, true, 64), (52, true, 10), (54, true, 10), (55, true, 6), (56, true, 6), (57, true, 6), (58, true, 2), (59, true, 4), (61, true, 44), (62, true, 20), (64, true, 6), (66, true, 20), (67, true, 10), (69, true, 10), (70, true, 10), (72, true, 10), (73, true, 6), (74, true, 6), (75, true, 6), (76, true, 6), (78, true, 4), (79, true, 2), (80, true, 1), (81, true, 4), (83, true, 10), (84, true, 10), (85, true, 10), (86, true, 4), (87, true, 10), (88, true, 10), (89, false, 50), (90, true, 10), (93, true, 10), (95, true, 74), (96, true, 44), (98, false, 74)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse101_subset r hr


end ProofLab.Erdos1011N41
