import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse49

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf98 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], some (1 : Int), none⟩, ⟨[(1334, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1326, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], some (1 : Int), none⟩, ⟨[(1334, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1326, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse49)
    (cert := [(1, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 4), (16, true, 1), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 5), (23, true, 3), (26, true, 3), (28, true, 3), (31, true, 5), (33, true, 1), (34, true, 1), (35, true, 2), (37, true, 1), (38, true, 5), (40, true, 5), (41, true, 34), (43, true, 23), (45, true, 5), (47, true, 3), (49, true, 3), (51, true, 3), (53, true, 1), (55, true, 4), (58, true, 5), (59, true, 4), (61, true, 1), (63, true, 5), (65, true, 3), (67, true, 3), (69, true, 3), (71, true, 5), (74, true, 5), (75, true, 5), (76, true, 5), (78, true, 6), (79, true, 3), (80, true, 5), (81, true, 3), (82, true, 3), (83, true, 3), (86, true, 3), (87, true, 3), (88, true, 3), (90, true, 5), (91, true, 5), (93, true, 5), (96, true, 5), (98, true, 5), (101, true, 2), (102, true, 1), (103, true, 6), (104, true, 6), (105, true, 6), (106, true, 6), (107, true, 6), (108, true, 18), (109, true, 18), (112, false, 34), (113, false, 23), (119, false, 18), (121, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse49_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf99 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], some (1 : Int), none⟩, ⟨[(1334, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1326, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1432, (1 : Int))], some (1 : Int), none⟩, ⟨[(1334, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1326, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse49)
    (cert := [(0, true, 152), (1, true, 152), (2, true, 152), (3, true, 152), (4, true, 152), (7, true, 152), (8, true, 152), (9, true, 152), (10, true, 104), (11, true, 190), (16, true, 8), (17, true, 40), (18, true, 152), (20, true, 152), (21, true, 48), (22, true, 152), (23, true, 152), (24, true, 38), (25, true, 114), (26, true, 152), (27, true, 76), (28, true, 152), (29, true, 152), (30, true, 38), (32, true, 48), (33, true, 32), (36, true, 16), (38, true, 48), (39, true, 48), (42, true, 190), (44, true, 48), (46, true, 342), (48, true, 38), (49, true, 152), (50, true, 152), (51, true, 342), (52, true, 24), (54, true, 16), (56, true, 8), (57, true, 48), (60, true, 48), (62, true, 40), (63, true, 8), (64, true, 3524), (66, true, 342), (68, true, 342), (70, true, 342), (72, true, 48), (73, true, 48), (75, true, 48), (77, true, 48), (79, true, 684), (80, true, 48), (84, true, 684), (85, true, 342), (88, true, 684), (89, true, 342), (90, true, 48), (92, true, 48), (94, true, 48), (95, true, 48), (97, true, 48), (99, true, 48), (100, true, 123), (103, true, 152), (105, true, 152), (106, true, 152), (107, true, 152), (109, true, 304), (114, false, 190), (119, false, 304), (122, false, 3524)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse49_subset r hr


end ProofLab.Erdos1011N41
