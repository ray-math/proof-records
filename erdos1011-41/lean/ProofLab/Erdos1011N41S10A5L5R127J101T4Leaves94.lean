import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse94

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf188 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1592, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], some (1 : Int), none⟩, ⟨[(1422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1549, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1592, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], some (1 : Int), none⟩, ⟨[(1422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1549, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse94)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 1), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 1), (17, true, 2), (18, true, 1), (20, true, 1), (21, true, 1), (23, true, 1), (25, true, 1), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 1), (31, true, 2), (32, true, 2), (33, true, 2), (35, true, 1), (36, true, 1), (39, true, 1), (41, true, 8), (43, true, 2), (44, true, 1), (46, true, 1), (49, true, 1), (50, true, 1), (51, true, 1), (53, true, 1), (54, true, 1), (55, true, 1), (58, true, 1), (60, true, 1), (61, true, 1), (63, true, 1), (64, true, 1), (66, true, 1), (67, true, 1), (69, true, 1), (70, true, 1), (71, true, 1), (73, true, 1), (74, true, 2), (75, true, 1), (77, true, 1), (78, true, 1), (79, true, 1), (81, true, 1), (82, true, 1), (84, true, 1), (85, true, 1), (87, true, 1), (90, true, 1), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 2), (95, true, 2), (97, true, 2), (98, true, 15), (101, false, 8), (104, false, 2), (111, false, 2), (113, false, 15)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse94_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf189 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1592, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], some (1 : Int), none⟩, ⟨[(1422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1421, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1592, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], some (1 : Int), none⟩, ⟨[(1422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1421, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse94)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 3), (4, true, 6), (5, true, 6), (6, true, 3), (7, true, 6), (8, true, 2), (9, true, 2), (10, true, 1), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 6), (18, true, 5), (19, true, 3), (21, true, 3), (22, true, 3), (24, true, 1), (25, true, 4), (34, true, 5), (36, true, 5), (37, true, 1), (38, true, 4), (40, true, 9), (42, true, 4), (43, true, 44), (45, true, 5), (47, true, 3), (48, true, 3), (50, true, 3), (52, true, 5), (53, true, 5), (54, true, 5), (56, true, 5), (57, true, 3), (59, true, 3), (61, true, 3), (62, true, 5), (65, true, 5), (66, true, 5), (68, true, 5), (69, true, 3), (70, true, 3), (71, true, 3), (72, true, 5), (75, true, 6), (76, true, 3), (79, true, 3), (80, true, 6), (81, true, 5), (83, true, 5), (84, true, 5), (86, true, 5), (88, true, 5), (89, true, 2), (90, true, 1), (91, true, 6), (92, true, 6), (93, true, 6), (94, true, 6), (95, true, 6), (96, true, 30), (97, true, 12), (100, false, 9), (102, false, 4), (104, false, 44), (111, false, 12), (114, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse94_subset r hr


end ProofLab.Erdos1011N41
