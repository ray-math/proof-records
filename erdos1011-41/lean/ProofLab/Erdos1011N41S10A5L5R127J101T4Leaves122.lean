import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse122

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf244 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1592, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1556, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1592, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1556, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse122)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 30), (9, true, 6), (11, true, 6), (12, true, 6), (14, true, 6), (15, true, 6), (16, true, 6), (18, true, 4), (19, true, 2), (20, true, 2), (21, true, 6), (22, true, 6), (24, true, 6), (25, true, 4), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 6), (32, true, 4), (33, true, 2), (34, true, 2), (36, true, 4), (37, true, 36), (39, true, 6), (41, true, 2), (42, true, 40), (44, true, 4), (45, true, 30), (48, true, 6), (49, true, 6), (50, true, 4), (51, true, 4), (53, true, 4), (55, true, 4), (56, true, 6), (57, true, 6), (58, true, 6), (59, true, 4), (62, true, 4), (64, true, 4), (66, true, 4), (67, true, 12), (70, true, 4), (72, true, 12), (73, true, 6), (77, true, 12), (78, true, 6), (79, true, 4), (81, true, 4), (83, true, 4), (85, true, 4), (87, true, 4), (88, true, 1), (89, true, 2), (91, true, 6), (92, true, 6), (93, true, 6), (94, true, 6), (95, true, 6), (96, true, 24), (98, false, 36), (100, false, 2), (102, false, 40), (110, false, 24), (111, true, 6), (112, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse122_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf245 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1592, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1556, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1592, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1460, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1556, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse122)
    (cert := [(0, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 6), (10, true, 4), (12, true, 10), (13, true, 10), (14, true, 64), (15, true, 10), (16, true, 6), (17, true, 4), (18, true, 6), (19, true, 2), (20, true, 4), (21, true, 10), (22, true, 10), (23, true, 10), (25, true, 6), (28, true, 10), (29, true, 10), (30, true, 4), (31, true, 2), (35, true, 6), (36, true, 6), (37, true, 4), (38, true, 60), (39, true, 14), (40, true, 4), (41, true, 50), (43, true, 6), (46, true, 48), (47, true, 54), (49, true, 10), (50, true, 6), (51, true, 6), (52, true, 6), (54, true, 6), (56, true, 10), (57, true, 10), (58, true, 10), (60, true, 6), (61, true, 2), (62, true, 4), (63, true, 6), (65, true, 6), (68, true, 14), (69, true, 6), (70, true, 6), (71, true, 20), (74, true, 10), (75, true, 10), (76, true, 10), (78, true, 10), (80, true, 6), (81, true, 6), (82, true, 6), (84, true, 6), (86, true, 6), (88, true, 1), (89, true, 4), (90, true, 10), (91, true, 10), (93, true, 4), (94, true, 10), (95, true, 10), (96, true, 20), (98, false, 4), (99, false, 60), (100, false, 50), (101, false, 4), (110, false, 20), (111, true, 14), (112, true, 38), (113, false, 64)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse122_subset r hr


end ProofLab.Erdos1011N41
