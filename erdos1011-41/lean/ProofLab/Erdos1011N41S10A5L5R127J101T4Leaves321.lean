import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse321

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf642 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse321)
    (cert := [(1, true, 2), (2, true, 15), (3, true, 2), (5, true, 2), (6, true, 1), (7, true, 2), (10, true, 2), (11, true, 1), (12, true, 2), (15, true, 2), (16, true, 2), (21, true, 1), (22, true, 1), (23, true, 2), (25, true, 2), (26, true, 2), (29, true, 1), (31, true, 1), (33, true, 1), (34, true, 1), (37, true, 23), (38, true, 2), (41, true, 2), (42, true, 1), (43, true, 13), (47, true, 2), (49, true, 11), (50, true, 1), (51, true, 1), (52, true, 1), (53, true, 1), (54, true, 2), (55, true, 2), (57, true, 2), (60, true, 2), (61, true, 1), (62, true, 1), (63, true, 1), (65, true, 1), (66, true, 4), (68, true, 1), (70, true, 4), (71, true, 2), (73, true, 2), (74, true, 2), (76, true, 2), (77, true, 1), (78, true, 1), (79, true, 1), (80, true, 1), (82, true, 1), (84, true, 1), (86, true, 2), (87, true, 2), (88, true, 2), (89, true, 1), (90, true, 2), (91, true, 2), (93, false, 23), (94, true, 2), (95, true, 2), (99, true, 9), (100, true, 2), (101, false, 15)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse321_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf643 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse321)
    (cert := [(0, true, 22), (4, true, 22), (5, true, 22), (8, true, 22), (9, true, 22), (12, true, 22), (13, true, 22), (14, true, 22), (17, true, 22), (18, true, 11), (19, true, 11), (20, true, 10), (22, true, 10), (24, true, 22), (25, true, 22), (26, true, 22), (27, true, 2), (28, true, 2), (30, true, 6), (31, true, 10), (32, true, 10), (34, true, 6), (35, true, 1), (36, true, 3), (37, true, 100), (38, true, 22), (39, true, 22), (40, true, 44), (41, true, 22), (42, true, 10), (44, true, 22), (45, true, 99), (46, true, 77), (48, true, 22), (50, true, 10), (51, true, 10), (52, true, 10), (53, true, 10), (54, true, 22), (56, true, 22), (58, true, 22), (59, true, 22), (61, true, 10), (62, true, 10), (63, true, 10), (64, true, 10), (67, true, 44), (68, true, 10), (69, true, 44), (72, true, 22), (75, true, 44), (76, true, 22), (77, true, 10), (78, true, 10), (79, true, 10), (81, true, 10), (82, true, 9), (83, true, 1), (84, true, 10), (85, true, 1), (86, true, 22), (87, true, 22), (88, true, 22), (89, true, 22), (90, true, 22), (91, true, 22), (93, false, 100), (94, true, 22), (95, true, 22), (96, false, 44), (98, true, 22), (100, true, 22), (101, true, 99), (102, false, 99)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse321_subset r hr


end ProofLab.Erdos1011N41
