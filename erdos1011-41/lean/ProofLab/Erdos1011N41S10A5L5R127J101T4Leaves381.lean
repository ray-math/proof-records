import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse381

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf762 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse381)
    (cert := [(1, true, 42), (2, true, 42), (3, true, 42), (4, true, 42), (5, true, 42), (6, true, 42), (7, true, 18), (8, true, 2), (9, true, 18), (10, true, 2), (11, true, 42), (14, true, 42), (15, true, 42), (17, true, 16), (18, true, 4), (20, true, 2), (21, true, 18), (24, true, 20), (26, true, 20), (27, true, 42), (28, true, 42), (29, true, 42), (30, true, 168), (31, true, 42), (32, true, 42), (33, true, 84), (35, true, 20), (36, true, 42), (37, true, 42), (39, true, 126), (43, true, 42), (44, true, 20), (46, true, 20), (48, true, 20), (50, true, 8), (51, true, 10), (52, true, 2), (54, true, 42), (55, true, 42), (56, true, 42), (58, true, 20), (60, true, 20), (62, true, 20), (64, true, 20), (68, true, 84), (69, true, 2), (70, true, 18), (74, true, 84), (75, true, 42), (76, true, 84), (79, true, 42), (81, true, 16), (82, true, 4), (84, true, 20), (85, true, 20), (87, true, 20), (89, true, 20), (91, true, 20), (92, true, 1), (94, true, 42), (95, true, 42), (96, true, 42), (98, true, 42), (99, true, 42), (101, true, 42), (103, false, 42), (104, true, 42), (106, true, 42), (107, true, 168), (108, true, 168), (109, false, 168)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse381_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf763 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse381)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (10, true, 2), (12, true, 1), (13, true, 1), (16, true, 1), (19, true, 2), (22, true, 2), (23, true, 2), (25, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (31, true, 2), (32, true, 2), (33, true, 8), (34, true, 18), (35, true, 2), (36, true, 1), (38, true, 1), (40, true, 2), (41, true, 1), (42, true, 6), (43, true, 6), (45, true, 2), (47, true, 2), (49, true, 2), (52, true, 2), (53, true, 1), (55, true, 1), (57, true, 1), (59, true, 2), (61, true, 2), (63, true, 2), (64, true, 2), (65, true, 1), (66, true, 1), (67, true, 1), (71, true, 2), (72, true, 1), (73, true, 1), (74, true, 1), (77, true, 1), (78, true, 2), (80, true, 2), (83, true, 2), (86, true, 2), (88, true, 2), (90, true, 2), (93, true, 1), (94, true, 2), (96, true, 2), (97, true, 2), (98, true, 2), (99, true, 2), (101, true, 2), (103, false, 6), (104, true, 2), (106, true, 2), (107, true, 12), (109, true, 8), (112, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse381_subset r hr


end ProofLab.Erdos1011N41
