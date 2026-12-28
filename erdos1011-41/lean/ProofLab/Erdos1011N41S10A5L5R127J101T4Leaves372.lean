import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse372

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf744 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse372)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (5, true, 8), (7, true, 8), (9, true, 8), (10, true, 8), (12, true, 6), (13, true, 14), (14, true, 4), (15, true, 2), (16, true, 8), (17, true, 8), (18, true, 6), (19, true, 8), (20, true, 4), (21, true, 2), (22, true, 8), (23, true, 6), (25, true, 14), (26, true, 2), (27, true, 4), (28, true, 8), (29, true, 14), (30, true, 14), (31, true, 8), (32, true, 8), (33, true, 8), (35, true, 52), (37, true, 98), (38, true, 132), (39, true, 14), (40, true, 14), (42, true, 14), (43, true, 14), (45, true, 90), (46, true, 14), (47, true, 14), (48, true, 14), (49, true, 14), (50, true, 8), (51, true, 6), (52, true, 4), (53, true, 8), (54, true, 2), (55, true, 2), (56, true, 12), (59, true, 6), (60, true, 8), (61, true, 14), (62, true, 14), (63, true, 14), (64, true, 28), (65, true, 6), (66, true, 8), (68, true, 28), (70, true, 14), (72, true, 28), (74, true, 8), (75, true, 6), (77, true, 14), (78, true, 14), (80, true, 14), (81, true, 14), (82, true, 14), (83, true, 7), (84, true, 8), (86, true, 8), (87, true, 8), (88, true, 8), (90, true, 8), (92, false, 90), (93, true, 8), (94, true, 98), (95, true, 8), (98, false, 132), (99, false, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse372_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf745 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse372)
    (cert := [(3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (13, true, 2), (16, true, 2), (17, true, 2), (20, true, 2), (22, true, 2), (24, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 10), (36, true, 2), (37, true, 10), (38, true, 20), (39, true, 2), (40, true, 2), (41, true, 2), (44, true, 2), (45, true, 8), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (53, true, 2), (57, true, 2), (58, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 4), (65, true, 2), (67, true, 4), (69, true, 2), (71, true, 2), (73, true, 2), (76, true, 2), (77, true, 2), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 1), (84, true, 2), (85, true, 2), (86, true, 2), (87, true, 2), (88, true, 2), (90, true, 2), (92, false, 8), (93, true, 2), (94, true, 10), (95, true, 2), (98, false, 20), (99, true, 2), (100, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse372_subset r hr


end ProofLab.Erdos1011N41
