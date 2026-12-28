import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse347

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf694 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(1348, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(1348, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse347)
    (cert := [(1, true, 2), (2, true, 2), (4, true, 2), (6, true, 2), (8, true, 12), (9, true, 2), (10, true, 2), (13, true, 2), (14, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (24, true, 2), (26, true, 2), (27, true, 2), (28, true, 26), (30, true, 6), (31, true, 4), (32, true, 2), (34, true, 2), (35, true, 4), (36, true, 10), (37, true, 10), (42, true, 2), (43, true, 2), (44, true, 2), (46, true, 2), (48, true, 2), (49, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (60, true, 2), (61, true, 4), (63, true, 2), (67, true, 2), (68, true, 2), (70, true, 2), (71, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 2), (77, true, 2), (78, true, 2), (80, true, 2), (81, true, 1), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 2), (91, false, 26), (92, false, 6), (94, true, 16), (95, false, 4), (96, false, 2), (99, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse347_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf695 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(1348, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(1348, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse347)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 10), (4, true, 26), (5, true, 10), (7, true, 6), (10, true, 10), (11, true, 4), (12, true, 26), (13, true, 10), (14, true, 10), (15, true, 10), (17, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (23, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 46), (29, true, 10), (30, true, 90), (31, true, 10), (33, true, 10), (34, true, 10), (35, true, 10), (38, true, 26), (39, true, 26), (40, true, 26), (41, true, 10), (43, true, 10), (45, true, 10), (46, true, 10), (47, true, 10), (50, true, 10), (52, true, 10), (53, true, 10), (55, true, 10), (56, true, 10), (57, true, 10), (58, true, 10), (59, true, 10), (62, true, 20), (63, true, 10), (64, true, 6), (65, true, 12), (66, true, 2), (69, true, 16), (71, true, 4), (72, true, 16), (73, true, 10), (74, true, 10), (76, true, 10), (77, true, 10), (79, true, 10), (80, true, 10), (81, true, 5), (82, true, 10), (84, true, 10), (85, true, 10), (91, false, 46), (92, false, 90), (94, true, 20), (95, false, 10), (97, true, 10), (99, true, 68), (100, false, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse347_subset r hr


end ProofLab.Erdos1011N41
