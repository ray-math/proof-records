import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse95

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf190 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1592, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], some (1 : Int), none⟩, ⟨[(1422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1550, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1592, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], some (1 : Int), none⟩, ⟨[(1422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1550, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse95)
    (cert := [(0, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (9, true, 6), (10, true, 6), (11, true, 2), (12, true, 2), (13, true, 1), (14, true, 6), (15, true, 6), (17, true, 5), (18, true, 3), (20, true, 3), (21, true, 3), (27, true, 5), (29, true, 6), (30, true, 3), (31, true, 3), (32, true, 6), (33, true, 6), (34, true, 6), (35, true, 4), (36, true, 1), (38, true, 4), (39, true, 1), (42, true, 5), (43, true, 7), (45, true, 44), (48, true, 5), (49, true, 3), (51, true, 3), (52, true, 3), (54, true, 5), (55, true, 5), (56, true, 5), (59, true, 5), (60, true, 3), (63, true, 3), (64, true, 3), (67, true, 5), (68, true, 3), (69, true, 1), (70, true, 1), (72, true, 5), (73, true, 5), (75, true, 6), (76, true, 3), (77, true, 5), (79, true, 6), (82, true, 3), (84, true, 3), (85, true, 3), (86, true, 3), (88, true, 5), (90, true, 5), (91, true, 5), (93, true, 5), (94, true, 5), (96, true, 2), (97, true, 1), (98, true, 6), (99, true, 6), (100, true, 6), (101, true, 6), (102, true, 12), (104, true, 30), (107, false, 7), (109, false, 44), (118, false, 12), (122, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse95_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf191 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1592, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], some (1 : Int), none⟩, ⟨[(1422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1550, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1908, (1 : Int))], some (1 : Int), none⟩, ⟨[(1542, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1592, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], some (1 : Int), none⟩, ⟨[(1422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1550, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1908, (1 : Int))], some (1 : Int), none⟩, ⟨[(1542, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse95)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 5), (14, true, 6), (15, true, 6), (16, true, 2), (17, true, 3), (19, true, 3), (20, true, 3), (22, true, 3), (23, true, 6), (24, true, 3), (25, true, 6), (26, true, 6), (28, true, 5), (37, true, 5), (38, true, 1), (39, true, 4), (40, true, 1), (41, true, 3), (42, true, 1), (43, true, 8), (44, true, 35), (46, true, 14), (47, true, 5), (49, true, 3), (50, true, 3), (52, true, 3), (53, true, 5), (55, true, 5), (57, true, 5), (58, true, 5), (61, true, 3), (62, true, 3), (65, true, 6), (66, true, 5), (68, true, 5), (71, true, 4), (72, true, 1), (73, true, 5), (74, true, 3), (75, true, 3), (76, true, 3), (78, true, 5), (79, true, 3), (80, true, 3), (81, true, 3), (83, true, 3), (84, true, 6), (87, true, 5), (89, true, 5), (92, true, 5), (93, true, 5), (95, true, 5), (96, true, 2), (97, true, 1), (98, true, 6), (99, true, 6), (100, true, 6), (101, true, 6), (102, true, 12), (103, true, 21), (105, true, 3), (107, false, 8), (108, false, 35), (111, false, 14), (118, false, 12), (123, false, 3), (124, false, 21)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse95_subset r hr


end ProofLab.Erdos1011N41
