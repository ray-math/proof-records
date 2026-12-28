import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse64

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf128 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse64)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (14, true, 2), (16, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 6), (28, true, 10), (29, true, 4), (30, true, 2), (32, true, 2), (33, true, 2), (34, true, 8), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 12), (43, true, 2), (45, true, 2), (47, true, 2), (48, true, 2), (50, true, 2), (52, true, 2), (54, true, 2), (56, true, 2), (57, true, 2), (59, true, 2), (62, true, 2), (63, true, 2), (65, true, 10), (68, true, 4), (70, true, 2), (71, true, 2), (73, true, 2), (75, true, 2), (76, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (81, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 1), (88, true, 2), (90, true, 2), (91, true, 2), (92, true, 2), (93, true, 2), (94, false, 6), (95, false, 10), (97, true, 4), (98, false, 8), (99, false, 2), (100, true, 4), (101, true, 18), (102, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse64_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf129 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse64)
    (cert := [(1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (9, true, 6), (10, true, 3), (12, true, 1), (13, true, 1), (14, true, 5), (15, true, 6), (17, true, 6), (19, true, 6), (20, true, 3), (21, true, 1), (22, true, 1), (23, true, 5), (25, true, 5), (26, true, 5), (27, true, 34), (28, true, 14), (30, true, 6), (31, true, 6), (32, true, 6), (34, true, 9), (35, true, 5), (37, true, 6), (38, true, 6), (39, true, 6), (40, true, 42), (43, true, 6), (44, true, 5), (46, true, 5), (48, true, 5), (49, true, 5), (51, true, 36), (53, true, 6), (55, true, 6), (58, true, 5), (60, true, 5), (61, true, 5), (64, true, 5), (66, true, 36), (67, true, 12), (69, true, 5), (72, true, 6), (73, true, 6), (74, true, 6), (76, true, 6), (77, true, 6), (79, true, 6), (80, true, 5), (81, true, 5), (82, true, 5), (84, true, 5), (85, true, 5), (86, true, 2), (87, true, 1), (88, true, 6), (89, true, 6), (90, true, 6), (91, true, 6), (92, true, 6), (93, true, 6), (94, false, 34), (95, false, 14), (96, true, 6), (97, true, 6), (98, false, 9), (99, false, 6), (101, true, 48), (102, true, 36), (103, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse64_subset r hr


end ProofLab.Erdos1011N41
