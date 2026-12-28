import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1452, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1453, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1422, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1452, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1453, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1422, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse5)
    (cert := [(2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 5), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 6), (18, true, 5), (19, true, 3), (22, true, 3), (23, true, 3), (24, true, 5), (27, true, 5), (28, true, 1), (29, true, 1), (30, true, 3), (31, true, 1), (32, true, 3), (33, true, 1), (34, true, 37), (36, true, 14), (38, true, 5), (41, true, 3), (42, true, 3), (43, true, 3), (44, true, 5), (46, true, 5), (48, true, 5), (51, true, 5), (52, true, 3), (53, true, 3), (55, true, 3), (56, true, 5), (58, true, 5), (60, true, 5), (61, true, 5), (62, true, 6), (63, true, 6), (64, true, 6), (65, true, 3), (66, true, 6), (68, true, 5), (70, true, 3), (72, true, 6), (73, true, 3), (74, true, 3), (75, true, 3), (76, true, 5), (77, true, 5), (78, true, 3), (79, true, 2), (80, true, 1), (81, true, 4), (82, true, 5), (84, true, 2), (85, true, 1), (86, true, 6), (88, true, 6), (89, true, 6), (90, true, 6), (92, true, 12), (93, true, 12), (95, false, 37), (97, false, 14), (100, false, 12), (107, true, 18), (111, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1452, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1453, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1414, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1452, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1453, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1414, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse5)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (11, true, 5), (12, true, 6), (13, true, 6), (16, true, 6), (17, true, 6), (18, true, 5), (20, true, 3), (21, true, 3), (23, true, 3), (25, true, 5), (26, true, 2), (27, true, 3), (28, true, 4), (29, true, 1), (31, true, 1), (32, true, 1), (33, true, 3), (34, true, 8), (35, true, 29), (37, true, 14), (39, true, 5), (40, true, 3), (42, true, 3), (43, true, 3), (45, true, 5), (47, true, 5), (49, true, 5), (50, true, 5), (52, true, 3), (53, true, 3), (54, true, 3), (57, true, 5), (58, true, 5), (59, true, 4), (60, true, 1), (61, true, 5), (62, true, 6), (63, true, 6), (64, true, 6), (65, true, 3), (66, true, 3), (67, true, 3), (69, true, 5), (71, true, 3), (72, true, 6), (73, true, 3), (75, true, 6), (76, true, 5), (77, true, 5), (79, true, 5), (80, true, 5), (83, true, 5), (84, true, 2), (85, true, 1), (86, true, 6), (87, true, 6), (88, true, 6), (90, true, 6), (91, true, 12), (93, true, 12), (95, false, 8), (96, false, 29), (99, false, 14), (100, false, 12), (107, true, 18), (112, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse5_subset r hr


end ProofLab.Erdos1011N41
