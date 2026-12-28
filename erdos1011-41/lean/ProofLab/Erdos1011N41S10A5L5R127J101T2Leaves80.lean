import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse80

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf160 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse80)
    (cert := [(0, true, 2), (2, true, 1), (3, true, 2), (4, true, 11), (6, true, 2), (7, true, 2), (8, true, 1), (9, true, 2), (10, true, 2), (12, true, 1), (13, true, 1), (15, true, 1), (16, true, 1), (18, true, 2), (19, true, 2), (22, true, 2), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (29, true, 1), (30, true, 1), (32, true, 2), (33, true, 16), (34, true, 8), (35, true, 2), (36, true, 9), (38, true, 2), (40, true, 2), (41, true, 2), (43, true, 2), (45, true, 2), (46, true, 9), (48, true, 2), (49, true, 2), (50, true, 2), (52, true, 2), (53, true, 2), (55, true, 2), (56, true, 2), (58, true, 2), (59, true, 11), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (67, true, 9), (68, true, 2), (69, true, 4), (72, true, 2), (74, true, 4), (76, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (87, true, 2), (88, true, 1), (90, true, 2), (91, true, 2), (93, true, 2), (94, true, 2), (95, false, 16), (96, false, 8), (97, true, 2), (99, true, 2), (100, true, 13), (102, true, 11), (103, true, 11), (104, false, 9)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse80_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf161 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse80)
    (cert := [(1, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (10, true, 2), (11, true, 2), (14, true, 2), (17, true, 2), (18, true, 2), (20, true, 2), (21, true, 2), (23, true, 2), (27, true, 2), (28, true, 2), (31, true, 2), (33, true, 10), (34, true, 14), (35, true, 2), (37, true, 10), (38, true, 2), (39, true, 2), (40, true, 2), (42, true, 2), (44, true, 2), (45, true, 2), (47, true, 8), (49, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (57, true, 2), (60, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (68, true, 2), (70, true, 2), (71, true, 2), (73, true, 2), (75, true, 4), (77, true, 2), (78, true, 4), (81, true, 2), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 2), (88, true, 1), (89, true, 2), (92, true, 2), (93, true, 2), (94, true, 2), (95, false, 10), (96, false, 14), (97, true, 2), (98, true, 2), (99, true, 2), (102, true, 4), (103, true, 12), (106, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse80_subset r hr


end ProofLab.Erdos1011N41
