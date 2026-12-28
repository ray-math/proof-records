import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse2)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (4, true, 10), (5, true, 4), (6, true, 6), (7, true, 10), (8, true, 10), (9, true, 76), (10, true, 4), (12, true, 6), (14, true, 10), (16, true, 4), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 2), (22, true, 2), (23, true, 10), (25, true, 10), (27, true, 10), (29, true, 4), (32, true, 4), (35, true, 4), (37, true, 4), (39, true, 86), (40, true, 6), (41, true, 10), (43, true, 4), (45, true, 2), (46, true, 76), (47, true, 66), (52, true, 10), (53, true, 4), (56, true, 4), (58, true, 4), (59, true, 4), (60, true, 10), (63, true, 10), (64, true, 6), (65, true, 4), (66, true, 4), (68, true, 2), (70, true, 2), (71, true, 4), (72, true, 4), (74, true, 14), (75, true, 6), (77, true, 4), (78, true, 20), (80, true, 10), (82, true, 10), (83, true, 10), (85, true, 10), (86, true, 4), (87, true, 4), (88, true, 4), (90, true, 4), (91, true, 4), (93, true, 4), (94, true, 1), (95, true, 10), (96, true, 6), (97, true, 10), (98, true, 10), (99, true, 10), (100, true, 30), (103, false, 86), (104, false, 10), (105, false, 6), (107, false, 30), (108, true, 68), (112, false, 76)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse2_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse2)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 10), (4, true, 10), (5, true, 8), (6, true, 2), (7, true, 10), (10, true, 8), (11, true, 10), (13, true, 2), (15, true, 2), (16, true, 2), (17, true, 4), (18, true, 10), (20, true, 10), (22, true, 8), (24, true, 10), (26, true, 10), (28, true, 10), (30, true, 8), (31, true, 2), (33, true, 6), (34, true, 8), (36, true, 8), (38, true, 20), (39, true, 38), (40, true, 2), (41, true, 22), (42, true, 8), (44, true, 10), (45, true, 12), (48, true, 10), (49, true, 52), (50, true, 10), (51, true, 10), (52, true, 2), (54, true, 8), (55, true, 8), (57, true, 8), (59, true, 8), (60, true, 10), (61, true, 12), (62, true, 42), (64, true, 10), (67, true, 8), (69, true, 8), (71, true, 8), (73, true, 8), (75, true, 20), (76, true, 8), (79, true, 20), (81, true, 10), (84, true, 20), (85, true, 10), (86, true, 8), (87, true, 8), (88, true, 6), (89, true, 2), (90, true, 8), (91, true, 8), (92, true, 3), (93, true, 2), (95, true, 10), (96, true, 2), (97, true, 10), (98, true, 10), (99, true, 10), (100, true, 20), (102, false, 20), (103, false, 38), (104, false, 22), (105, false, 2), (107, false, 20), (108, true, 12), (110, true, 2), (111, true, 12), (112, true, 62), (113, false, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse2_subset r hr


end ProofLab.Erdos1011N41
