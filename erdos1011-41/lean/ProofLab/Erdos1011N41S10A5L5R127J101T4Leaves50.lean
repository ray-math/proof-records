import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse50

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf100 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], some (1 : Int), none⟩, ⟨[(1334, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1326, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], some (1 : Int), none⟩, ⟨[(1334, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1326, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse50)
    (cert := [(0, true, 18), (1, true, 18), (3, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 18), (9, true, 18), (11, true, 18), (12, true, 18), (13, true, 18), (14, true, 18), (15, true, 18), (17, true, 2), (18, true, 16), (19, true, 18), (20, true, 18), (23, true, 18), (24, true, 18), (25, true, 18), (27, true, 36), (28, true, 54), (30, true, 162), (33, true, 18), (35, true, 18), (36, true, 18), (39, true, 18), (41, true, 18), (42, true, 18), (44, true, 18), (47, true, 18), (48, true, 12), (49, true, 6), (50, true, 18), (53, true, 18), (54, true, 18), (55, true, 18), (56, true, 18), (59, true, 18), (60, true, 2), (61, true, 20), (62, true, 8), (63, true, 4), (64, true, 2), (65, true, 18), (66, true, 2), (67, true, 20), (69, true, 14), (70, true, 2), (71, true, 20), (74, true, 36), (75, true, 18), (77, true, 18), (79, true, 18), (80, true, 18), (83, true, 18), (84, true, 18), (85, true, 9), (86, true, 18), (87, true, 18), (88, true, 18), (90, true, 54), (93, false, 36), (94, false, 162), (100, false, 54), (104, false, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse50_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf101 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], some (1 : Int), none⟩, ⟨[(1334, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1326, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], some (1 : Int), none⟩, ⟨[(1334, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1326, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse50)
    (cert := [(1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (13, true, 2), (14, true, 2), (16, true, 2), (17, true, 2), (19, true, 2), (21, true, 2), (22, true, 2), (24, true, 2), (26, true, 2), (27, true, 14), (29, true, 6), (30, true, 2), (31, true, 6), (32, true, 2), (34, true, 2), (37, true, 2), (38, true, 4), (40, true, 2), (43, true, 2), (45, true, 2), (46, true, 2), (48, true, 2), (51, true, 2), (52, true, 2), (54, true, 2), (55, true, 2), (57, true, 2), (58, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (67, true, 2), (68, true, 2), (72, true, 2), (73, true, 4), (75, true, 2), (76, true, 2), (78, true, 2), (81, true, 2), (82, true, 2), (84, true, 2), (85, true, 1), (86, true, 2), (87, true, 2), (88, true, 2), (89, true, 2), (90, true, 4), (93, false, 14), (94, false, 2), (96, false, 6), (100, false, 4), (104, true, 6), (105, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse50_subset r hr


end ProofLab.Erdos1011N41
