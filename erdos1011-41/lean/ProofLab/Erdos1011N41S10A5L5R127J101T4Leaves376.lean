import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse376

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf752 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse376)
    (cert := [(1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 1), (13, true, 1), (16, true, 2), (17, true, 2), (18, true, 2), (20, true, 1), (21, true, 1), (22, true, 1), (24, true, 1), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 6), (31, true, 5), (32, true, 2), (34, true, 1), (36, true, 2), (38, true, 2), (39, true, 4), (43, true, 4), (44, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 2), (51, true, 2), (52, true, 2), (54, true, 1), (56, true, 1), (57, true, 1), (60, true, 1), (61, true, 2), (64, true, 2), (66, true, 1), (69, true, 4), (70, true, 2), (71, true, 4), (73, true, 2), (74, true, 1), (76, true, 1), (78, true, 1), (80, true, 1), (82, true, 1), (83, true, 1), (86, true, 2), (88, true, 2), (89, true, 2), (90, true, 2), (93, true, 2), (95, false, 4), (96, true, 2), (97, true, 5), (98, true, 2), (101, true, 2), (102, true, 2), (103, true, 6), (104, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse376_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf753 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1414, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1414, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse376)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 6), (11, true, 10), (12, true, 10), (14, true, 6), (15, true, 5), (17, true, 5), (19, true, 5), (20, true, 6), (21, true, 6), (23, true, 6), (25, true, 6), (26, true, 10), (28, true, 4), (29, true, 10), (31, true, 60), (32, true, 10), (33, true, 6), (35, true, 5), (37, true, 5), (40, true, 5), (41, true, 10), (42, true, 60), (43, true, 50), (45, true, 6), (46, true, 6), (47, true, 6), (48, true, 6), (50, true, 5), (51, true, 5), (52, true, 5), (53, true, 6), (55, true, 6), (57, true, 4), (58, true, 2), (59, true, 4), (60, true, 2), (62, true, 10), (63, true, 5), (65, true, 6), (67, true, 5), (68, true, 10), (71, true, 5), (72, true, 10), (75, true, 6), (76, true, 6), (77, true, 4), (78, true, 2), (79, true, 4), (81, true, 2), (82, true, 6), (84, true, 1), (85, true, 4), (86, true, 10), (87, true, 10), (88, true, 10), (89, true, 10), (91, true, 20), (93, true, 10), (95, false, 50), (96, true, 4), (97, true, 60), (101, true, 10), (102, true, 10), (104, true, 70), (105, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse376_subset r hr


end ProofLab.Erdos1011N41
