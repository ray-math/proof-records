import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse1)
    (cert := [(2, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (17, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (24, true, 2), (26, true, 2), (28, true, 2), (31, true, 2), (34, true, 2), (35, true, 6), (36, true, 10), (37, true, 6), (38, true, 2), (39, true, 4), (40, true, 2), (42, true, 2), (45, true, 2), (46, true, 4), (49, true, 2), (51, true, 2), (54, true, 2), (55, true, 2), (58, true, 2), (59, true, 2), (61, true, 2), (63, true, 2), (66, true, 2), (67, true, 2), (70, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (77, true, 4), (79, true, 2), (81, true, 4), (83, true, 2), (84, true, 2), (86, true, 2), (87, true, 2), (89, true, 2), (90, true, 2), (91, true, 1), (94, true, 2), (95, true, 2), (97, true, 2), (98, true, 2), (99, true, 4), (101, false, 6), (102, false, 10), (103, false, 2), (105, false, 4), (106, false, 4), (108, true, 6), (109, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse1)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 10), (4, true, 10), (7, true, 8), (9, true, 2), (10, true, 10), (11, true, 2), (12, true, 10), (13, true, 10), (14, true, 4), (15, true, 2), (16, true, 2), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 8), (21, true, 10), (22, true, 8), (23, true, 2), (25, true, 10), (27, true, 8), (29, true, 8), (30, true, 6), (32, true, 2), (33, true, 8), (36, true, 24), (38, true, 58), (40, true, 8), (41, true, 10), (42, true, 52), (43, true, 10), (44, true, 2), (45, true, 8), (47, true, 10), (48, true, 10), (50, true, 8), (51, true, 8), (52, true, 4), (53, true, 4), (56, true, 8), (57, true, 42), (60, true, 10), (62, true, 10), (64, true, 8), (65, true, 6), (66, true, 2), (68, true, 8), (69, true, 8), (71, true, 20), (75, true, 8), (76, true, 8), (78, true, 12), (80, true, 10), (82, true, 20), (83, true, 10), (85, true, 8), (86, true, 8), (88, true, 8), (89, true, 8), (90, true, 8), (91, true, 3), (92, true, 2), (93, true, 10), (95, true, 2), (96, true, 10), (97, true, 10), (98, true, 10), (99, true, 30), (102, false, 24), (103, false, 58), (106, false, 30), (107, true, 62), (109, true, 10), (110, false, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse1_subset r hr


end ProofLab.Erdos1011N41
