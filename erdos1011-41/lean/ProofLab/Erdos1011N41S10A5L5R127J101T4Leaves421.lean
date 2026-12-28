import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse421

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf842 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(805, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(805, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse421)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 3), (9, true, 3), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 3), (16, true, 3), (17, true, 3), (19, true, 3), (22, true, 10), (23, true, 7), (24, true, 10), (27, true, 10), (28, true, 10), (29, true, 10), (32, true, 3), (34, true, 5), (37, true, 5), (38, true, 5), (40, true, 1), (41, true, 2), (42, true, 10), (43, true, 10), (44, true, 10), (45, true, 10), (46, true, 10), (48, true, 3), (49, true, 3), (52, true, 3), (54, true, 5), (56, true, 5), (59, true, 5), (60, true, 2), (61, true, 1), (63, true, 3), (64, true, 3), (66, true, 2), (67, true, 1), (68, true, 5), (71, true, 5), (73, true, 5), (75, true, 2), (76, true, 1), (77, true, 10), (78, true, 5), (82, true, 10), (84, true, 5), (87, true, 3), (88, true, 3), (89, true, 3), (91, true, 3), (92, true, 2), (93, true, 1), (96, true, 3), (97, true, 2), (98, true, 10), (100, true, 10), (101, true, 10), (102, true, 10), (105, true, 10), (106, true, 7), (108, true, 10), (110, true, 10), (111, true, 10), (112, true, 10), (114, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse421_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf843 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse421)
    (cert := [(0, true, 126), (1, true, 126), (4, true, 126), (5, true, 126), (7, true, 126), (8, true, 54), (9, true, 54), (10, true, 126), (12, true, 126), (13, true, 126), (14, true, 54), (15, true, 54), (18, true, 54), (19, true, 18), (20, true, 18), (21, true, 18), (23, true, 126), (24, true, 126), (25, true, 126), (26, true, 378), (30, true, 126), (31, true, 126), (33, true, 54), (35, true, 126), (36, true, 42), (37, true, 84), (39, true, 126), (41, true, 54), (47, true, 54), (50, true, 18), (51, true, 36), (53, true, 54), (54, true, 56), (55, true, 70), (56, true, 56), (57, true, 70), (58, true, 126), (61, true, 54), (62, true, 54), (64, true, 18), (65, true, 36), (67, true, 54), (68, true, 14), (69, true, 84), (70, true, 140), (72, true, 14), (74, true, 36), (76, true, 18), (77, true, 98), (78, true, 14), (79, true, 140), (80, true, 14), (81, true, 140), (83, true, 252), (85, true, 126), (86, true, 36), (87, true, 18), (88, true, 54), (89, true, 54), (90, true, 54), (92, true, 54), (94, true, 54), (95, true, 9), (98, true, 126), (99, true, 126), (100, true, 126), (101, true, 126), (102, true, 126), (105, true, 252), (106, true, 126), (109, true, 252), (110, false, 378)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse421_subset r hr


end ProofLab.Erdos1011N41
