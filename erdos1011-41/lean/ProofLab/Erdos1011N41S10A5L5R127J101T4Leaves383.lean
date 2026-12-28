import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse383

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf766 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse383)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (4, true, 10), (5, true, 10), (7, true, 10), (8, true, 7), (10, true, 5), (11, true, 2), (14, true, 5), (15, true, 5), (18, true, 5), (20, true, 7), (21, true, 3), (22, true, 1), (23, true, 3), (24, true, 7), (25, true, 7), (26, true, 10), (27, true, 10), (28, true, 3), (29, true, 10), (32, true, 10), (33, true, 10), (34, true, 70), (36, true, 10), (37, true, 7), (39, true, 5), (42, true, 5), (43, true, 10), (45, true, 55), (46, true, 60), (47, true, 7), (48, true, 7), (50, true, 7), (52, true, 7), (54, true, 5), (55, true, 5), (57, true, 5), (60, true, 7), (61, true, 3), (62, true, 4), (64, true, 7), (66, true, 1), (67, true, 6), (69, true, 5), (70, true, 5), (71, true, 5), (73, true, 2), (74, true, 5), (75, true, 5), (76, true, 5), (78, true, 5), (81, true, 5), (82, true, 10), (83, true, 7), (84, true, 7), (86, true, 7), (88, true, 7), (90, true, 7), (92, true, 2), (93, true, 3), (94, true, 10), (95, true, 10), (96, true, 10), (97, true, 10), (98, true, 10), (100, true, 10), (102, false, 60), (103, true, 3), (105, true, 10), (106, true, 90), (108, true, 60), (110, true, 10), (111, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse383_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf767 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse383)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (12, true, 2), (13, true, 1), (16, true, 1), (17, true, 1), (19, true, 2), (21, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 1), (28, true, 2), (30, true, 8), (31, true, 2), (33, true, 1), (35, true, 18), (38, true, 2), (40, true, 1), (41, true, 1), (43, true, 1), (44, true, 2), (45, true, 8), (46, true, 6), (47, true, 2), (49, true, 2), (51, true, 2), (53, true, 2), (54, true, 1), (56, true, 1), (58, true, 1), (59, true, 2), (63, true, 2), (65, true, 2), (68, true, 2), (69, true, 2), (72, true, 1), (73, true, 2), (75, true, 1), (76, true, 1), (77, true, 1), (79, true, 2), (80, true, 1), (83, true, 2), (85, true, 2), (87, true, 2), (89, true, 2), (91, true, 2), (92, true, 1), (94, true, 2), (95, true, 2), (96, true, 2), (97, true, 2), (98, true, 2), (100, true, 2), (102, false, 6), (103, true, 2), (104, true, 8), (105, true, 1), (106, true, 1), (108, true, 10), (109, true, 2), (110, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse383_subset r hr


end ProofLab.Erdos1011N41
