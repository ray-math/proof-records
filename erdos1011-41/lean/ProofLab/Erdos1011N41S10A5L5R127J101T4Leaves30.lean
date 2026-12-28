import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse30

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf60 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse30)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (5, true, 10), (6, true, 6), (7, true, 10), (9, true, 4), (10, true, 10), (12, true, 10), (13, true, 10), (15, true, 6), (16, true, 6), (17, true, 10), (19, true, 10), (20, true, 10), (24, true, 6), (25, true, 4), (26, true, 2), (27, true, 10), (28, true, 10), (29, true, 6), (31, true, 2), (32, true, 4), (33, true, 2), (35, true, 48), (38, true, 6), (39, true, 10), (40, true, 64), (41, true, 10), (44, true, 10), (48, true, 6), (49, true, 6), (51, true, 2), (52, true, 4), (55, true, 6), (56, true, 44), (57, true, 54), (60, true, 10), (62, true, 10), (63, true, 6), (64, true, 6), (65, true, 6), (68, true, 6), (70, true, 20), (73, true, 6), (76, true, 10), (77, true, 10), (78, true, 10), (80, true, 10), (83, true, 10), (84, true, 10), (86, true, 6), (88, true, 6), (89, true, 2), (90, true, 4), (92, true, 6), (93, true, 6), (94, true, 1), (95, true, 4), (96, true, 10), (97, true, 4), (98, true, 10), (99, true, 10), (101, true, 20), (104, false, 2), (105, false, 48), (110, false, 20), (112, true, 64), (114, true, 44), (115, false, 64)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse30_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf61 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1496, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1588, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse30)
    (cert := [(0, true, 10), (1, true, 10), (4, true, 10), (5, true, 10), (6, true, 6), (8, true, 4), (10, true, 10), (11, true, 10), (12, true, 6), (13, true, 10), (14, true, 4), (15, true, 6), (16, true, 6), (17, true, 10), (18, true, 10), (21, true, 10), (22, true, 2), (23, true, 4), (25, true, 6), (27, true, 10), (28, true, 10), (29, true, 2), (30, true, 4), (32, true, 6), (33, true, 34), (34, true, 4), (35, true, 2), (36, true, 14), (37, true, 6), (39, true, 6), (40, true, 4), (41, true, 10), (42, true, 64), (43, true, 4), (45, true, 6), (46, true, 4), (47, true, 2), (50, true, 6), (53, true, 6), (54, true, 6), (56, true, 52), (58, true, 10), (59, true, 54), (61, true, 10), (63, true, 6), (64, true, 6), (66, true, 6), (67, true, 6), (69, true, 4), (71, true, 4), (72, true, 12), (74, true, 6), (75, true, 20), (79, true, 10), (80, true, 6), (81, true, 10), (82, true, 4), (84, true, 10), (85, true, 6), (87, true, 6), (90, true, 6), (91, true, 6), (93, true, 6), (94, true, 1), (95, true, 4), (96, true, 10), (97, true, 4), (98, true, 10), (99, true, 10), (100, true, 10), (101, true, 20), (104, false, 34), (105, false, 2), (106, false, 4), (107, false, 14), (110, false, 20), (113, true, 64), (114, true, 52), (116, false, 64)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse30_subset r hr


end ProofLab.Erdos1011N41
