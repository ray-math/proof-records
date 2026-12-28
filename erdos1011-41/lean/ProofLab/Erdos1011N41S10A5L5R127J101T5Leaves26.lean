import ProofLab.Erdos1011N41S10A5L5R127J101T5Sparse26

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf52 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse26)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 4), (13, true, 4), (14, true, 5), (17, true, 5), (19, true, 5), (20, true, 2), (22, true, 2), (24, true, 4), (25, true, 2), (26, true, 2), (29, true, 4), (30, true, 10), (31, true, 6), (33, true, 10), (36, true, 10), (37, true, 10), (38, true, 4), (41, true, 5), (43, true, 5), (44, true, 5), (45, true, 10), (46, true, 10), (47, true, 5), (49, true, 4), (50, true, 4), (52, true, 4), (53, true, 4), (56, true, 5), (57, true, 5), (59, true, 5), (60, true, 5), (61, true, 4), (63, true, 4), (65, true, 4), (67, true, 2), (69, true, 2), (71, true, 10), (73, true, 5), (75, true, 2), (76, true, 2), (78, true, 10), (81, true, 5), (84, true, 10), (85, true, 5), (86, true, 4), (89, true, 4), (91, true, 4), (92, true, 2), (93, true, 2), (94, true, 4), (98, true, 4), (99, true, 1), (100, true, 10), (101, true, 10), (103, true, 10), (104, true, 10), (107, true, 10), (108, true, 6), (109, true, 10), (112, true, 25), (113, true, 5), (118, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse26_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf53 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(622, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse26)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (5, true, 126), (6, true, 126), (8, true, 126), (9, true, 18), (10, true, 36), (11, true, 36), (12, true, 18), (15, true, 126), (16, true, 126), (18, true, 126), (21, true, 54), (23, true, 54), (26, true, 36), (27, true, 18), (28, true, 54), (30, true, 126), (31, true, 126), (32, true, 252), (34, true, 126), (35, true, 126), (39, true, 54), (40, true, 126), (42, true, 14), (43, true, 112), (47, true, 126), (48, true, 54), (50, true, 54), (51, true, 18), (52, true, 36), (53, true, 36), (54, true, 18), (55, true, 14), (56, true, 112), (58, true, 126), (60, true, 126), (62, true, 54), (64, true, 54), (66, true, 54), (68, true, 36), (69, true, 18), (70, true, 14), (72, true, 140), (73, true, 70), (74, true, 28), (76, true, 54), (77, true, 140), (78, true, 14), (79, true, 70), (80, true, 28), (82, true, 14), (83, true, 140), (85, true, 252), (87, true, 54), (88, true, 54), (90, true, 36), (91, true, 18), (93, true, 54), (95, true, 54), (96, true, 54), (97, true, 9), (100, true, 126), (102, true, 126), (103, true, 126), (104, true, 126), (107, true, 126), (108, true, 126), (110, false, 126), (114, true, 252), (115, false, 252)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse26_subset r hr


end ProofLab.Erdos1011N41
