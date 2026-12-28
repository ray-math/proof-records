import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse51

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf102 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], some (1 : Int), none⟩, ⟨[(1334, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1326, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], some (1 : Int), none⟩, ⟨[(1334, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1326, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse51)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 34), (9, true, 10), (11, true, 2), (12, true, 8), (13, true, 10), (15, true, 10), (16, true, 10), (19, true, 4), (20, true, 2), (21, true, 2), (22, true, 10), (23, true, 10), (24, true, 8), (26, true, 10), (28, true, 10), (29, true, 10), (30, true, 2), (31, true, 6), (33, true, 8), (36, true, 8), (37, true, 8), (39, true, 48), (42, true, 6), (43, true, 78), (45, true, 8), (46, true, 10), (48, true, 10), (49, true, 10), (50, true, 8), (51, true, 8), (53, true, 8), (55, true, 8), (56, true, 32), (57, true, 42), (60, true, 10), (61, true, 10), (62, true, 8), (65, true, 8), (67, true, 8), (69, true, 8), (70, true, 20), (73, true, 8), (75, true, 10), (76, true, 10), (77, true, 10), (80, true, 10), (81, true, 10), (82, true, 10), (83, true, 8), (85, true, 8), (87, true, 8), (89, true, 8), (91, true, 8), (92, true, 3), (93, true, 2), (95, true, 10), (96, true, 10), (97, true, 10), (98, true, 10), (99, true, 10), (100, true, 20), (102, false, 48), (104, false, 6), (106, false, 78), (110, false, 20), (113, true, 32), (116, false, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse51_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf103 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], some (1 : Int), none⟩, ⟨[(1334, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1326, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], some (1 : Int), none⟩, ⟨[(1334, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1326, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse51)
    (cert := [(0, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 8), (10, true, 2), (13, true, 10), (14, true, 52), (15, true, 10), (16, true, 8), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 10), (23, true, 10), (24, true, 8), (25, true, 2), (27, true, 8), (28, true, 10), (29, true, 10), (32, true, 8), (34, true, 8), (35, true, 8), (38, true, 8), (39, true, 12), (40, true, 50), (41, true, 2), (42, true, 70), (44, true, 8), (46, true, 8), (47, true, 2), (48, true, 10), (49, true, 10), (50, true, 8), (51, true, 8), (52, true, 8), (54, true, 8), (56, true, 36), (58, true, 10), (59, true, 42), (61, true, 10), (63, true, 8), (64, true, 6), (65, true, 2), (66, true, 8), (68, true, 8), (71, true, 12), (72, true, 8), (73, true, 8), (74, true, 20), (78, true, 10), (79, true, 2), (80, true, 2), (81, true, 16), (82, true, 10), (84, true, 8), (85, true, 8), (86, true, 8), (88, true, 8), (90, true, 8), (92, true, 3), (93, true, 2), (94, true, 10), (95, true, 10), (97, true, 2), (98, true, 10), (99, true, 10), (100, true, 20), (102, false, 12), (103, false, 50), (104, false, 70), (105, false, 2), (110, false, 20), (113, true, 36), (117, false, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse51_subset r hr


end ProofLab.Erdos1011N41
