import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse29

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf58 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse29)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 10), (5, true, 10), (6, true, 6), (7, true, 4), (8, true, 10), (9, true, 10), (10, true, 64), (12, true, 6), (13, true, 10), (14, true, 4), (17, true, 6), (18, true, 6), (20, true, 10), (23, true, 10), (25, true, 10), (28, true, 4), (29, true, 2), (33, true, 6), (34, true, 10), (35, true, 10), (37, true, 6), (39, true, 2), (40, true, 4), (41, true, 92), (42, true, 4), (43, true, 22), (44, true, 6), (48, true, 62), (49, true, 54), (54, true, 10), (56, true, 4), (58, true, 2), (60, true, 6), (62, true, 2), (63, true, 4), (65, true, 6), (68, true, 10), (70, true, 10), (72, true, 4), (73, true, 6), (74, true, 6), (76, true, 6), (77, true, 6), (79, true, 6), (81, true, 14), (82, true, 2), (83, true, 4), (85, true, 6), (86, true, 20), (88, true, 10), (90, true, 10), (91, true, 10), (93, true, 10), (96, true, 6), (97, true, 6), (100, true, 6), (102, true, 6), (104, true, 6), (105, true, 1), (106, true, 4), (108, true, 10), (109, true, 4), (110, true, 10), (111, true, 10), (112, true, 10), (113, true, 20), (116, false, 92), (117, false, 22), (118, false, 4), (122, false, 20), (124, true, 52), (125, false, 64)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse29_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf59 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse29)
    (cert := [(1, true, 228), (2, true, 228), (4, true, 228), (5, true, 228), (6, true, 228), (8, true, 228), (11, true, 228), (12, true, 228), (13, true, 228), (15, true, 180), (16, true, 190), (17, true, 48), (19, true, 48), (20, true, 38), (21, true, 228), (22, true, 152), (23, true, 190), (24, true, 228), (25, true, 114), (26, true, 228), (27, true, 76), (30, true, 48), (31, true, 36), (32, true, 12), (34, true, 228), (35, true, 228), (36, true, 48), (38, true, 48), (45, true, 48), (46, true, 190), (47, true, 228), (50, true, 38), (51, true, 228), (52, true, 152), (53, true, 114), (54, true, 228), (55, true, 76), (57, true, 48), (59, true, 48), (61, true, 12), (63, true, 36), (64, true, 24), (66, true, 24), (67, true, 4778), (69, true, 418), (71, true, 418), (73, true, 418), (75, true, 48), (76, true, 48), (78, true, 48), (80, true, 48), (83, true, 836), (84, true, 48), (87, true, 836), (89, true, 418), (92, true, 836), (93, true, 228), (94, true, 190), (95, true, 48), (98, true, 48), (99, true, 48), (101, true, 48), (103, true, 48), (106, true, 48), (107, true, 161), (108, true, 228), (110, true, 228), (111, true, 228), (112, true, 228), (113, true, 456), (122, false, 456), (126, false, 4778)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse29_subset r hr


end ProofLab.Erdos1011N41
