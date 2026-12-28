import ProofLab.Erdos1011N41S10A5L5R127J101T6Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1477, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1445, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1449, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1492, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1545, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1477, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1445, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1449, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1492, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1545, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse4)
    (cert := [(3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (14, true, 4), (16, true, 4), (18, true, 5), (24, true, 5), (26, true, 5), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 10), (31, true, 10), (32, true, 10), (33, true, 10), (34, true, 2), (35, true, 2), (37, true, 4), (39, true, 4), (41, true, 38), (43, true, 2), (44, true, 4), (46, true, 5), (48, true, 5), (50, true, 5), (51, true, 4), (53, true, 4), (54, true, 4), (55, true, 4), (58, true, 5), (59, true, 5), (60, true, 5), (61, true, 2), (62, true, 2), (63, true, 4), (65, true, 4), (67, true, 4), (69, true, 5), (70, true, 5), (71, true, 5), (74, true, 4), (75, true, 5), (76, true, 10), (78, true, 10), (79, true, 5), (81, true, 4), (82, true, 4), (84, true, 4), (85, true, 4), (87, true, 4), (90, true, 4), (91, true, 1), (92, true, 10), (95, true, 10), (96, true, 10), (97, true, 10), (99, true, 66), (102, false, 38), (105, false, 2), (114, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1477, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1445, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1449, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1492, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1545, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1513, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1477, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1445, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1449, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1492, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1545, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1513, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse4)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (6, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 3), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 3), (25, true, 3), (32, true, 4), (35, true, 4), (36, true, 4), (38, true, 4), (40, true, 6), (42, true, 2), (43, true, 40), (45, true, 4), (46, true, 3), (47, true, 3), (49, true, 3), (52, true, 4), (53, true, 4), (54, true, 4), (56, true, 4), (57, true, 3), (59, true, 3), (60, true, 3), (61, true, 4), (64, true, 4), (66, true, 4), (68, true, 4), (70, true, 3), (71, true, 3), (72, true, 3), (73, true, 4), (76, true, 6), (77, true, 3), (79, true, 6), (80, true, 3), (81, true, 4), (83, true, 4), (84, true, 4), (86, true, 4), (88, true, 4), (89, true, 1), (90, true, 2), (93, true, 6), (94, true, 6), (95, true, 6), (96, true, 6), (97, true, 6), (98, true, 30), (101, false, 6), (103, false, 2), (105, false, 40), (115, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse4_subset r hr


end ProofLab.Erdos1011N41
