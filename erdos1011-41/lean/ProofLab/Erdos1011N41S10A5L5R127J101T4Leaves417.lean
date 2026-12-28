import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse417

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf834 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse417)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 2), (9, true, 4), (10, true, 4), (11, true, 2), (13, true, 14), (15, true, 14), (16, true, 14), (18, true, 6), (21, true, 6), (23, true, 4), (24, true, 2), (25, true, 6), (27, true, 14), (28, true, 14), (29, true, 14), (31, true, 42), (32, true, 14), (34, true, 6), (36, true, 14), (37, true, 14), (38, true, 28), (42, true, 6), (43, true, 6), (45, true, 2), (46, true, 4), (48, true, 4), (49, true, 2), (51, true, 14), (53, true, 14), (54, true, 14), (55, true, 6), (56, true, 6), (58, true, 6), (60, true, 4), (61, true, 2), (65, true, 14), (66, true, 14), (68, true, 6), (70, true, 14), (71, true, 14), (72, true, 14), (73, true, 28), (76, true, 14), (78, true, 6), (79, true, 6), (81, true, 4), (82, true, 2), (84, true, 6), (86, true, 6), (87, true, 6), (88, true, 1), (90, true, 14), (91, true, 14), (92, true, 14), (93, true, 14), (96, true, 28), (97, true, 14), (99, true, 14), (102, true, 42), (104, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse417_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf835 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse417)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (12, true, 2), (14, true, 1), (15, true, 1), (17, true, 1), (19, true, 2), (20, true, 2), (22, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 8), (30, true, 2), (32, true, 2), (33, true, 18), (34, true, 2), (35, true, 6), (36, true, 1), (37, true, 1), (39, true, 2), (40, true, 2), (41, true, 5), (42, true, 2), (44, true, 2), (47, true, 2), (49, true, 2), (50, true, 1), (52, true, 1), (54, true, 1), (55, true, 2), (57, true, 2), (59, true, 2), (62, true, 2), (63, true, 1), (64, true, 1), (66, true, 1), (67, true, 2), (69, true, 1), (70, true, 1), (71, true, 1), (74, true, 1), (75, true, 2), (77, true, 2), (80, true, 2), (83, true, 2), (85, true, 2), (86, true, 2), (89, true, 1), (90, true, 2), (91, true, 2), (92, true, 2), (93, true, 2), (96, true, 12), (97, true, 2), (99, true, 2), (101, true, 2), (104, true, 8), (105, false, 6), (106, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse417_subset r hr


end ProofLab.Erdos1011N41
