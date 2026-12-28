import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse367

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf734 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse367)
    (cert := [(2, true, 16), (3, true, 16), (4, true, 16), (5, true, 16), (7, true, 16), (8, true, 16), (10, true, 16), (12, true, 16), (15, true, 11), (16, true, 11), (17, true, 5), (18, true, 6), (19, true, 16), (21, true, 16), (24, true, 16), (26, true, 16), (28, true, 64), (29, true, 16), (30, true, 16), (31, true, 16), (32, true, 144), (33, true, 16), (34, true, 16), (35, true, 16), (36, true, 16), (37, true, 48), (40, true, 8), (41, true, 3), (43, true, 11), (44, true, 11), (45, true, 16), (46, true, 16), (49, true, 16), (50, true, 16), (51, true, 11), (53, true, 11), (55, true, 10), (56, true, 1), (57, true, 16), (58, true, 16), (59, true, 16), (60, true, 16), (61, true, 8), (62, true, 5), (63, true, 5), (64, true, 9), (65, true, 16), (67, true, 4), (70, true, 23), (71, true, 1), (72, true, 5), (75, true, 27), (76, true, 6), (77, true, 16), (78, true, 16), (79, true, 16), (82, true, 16), (84, true, 16), (85, true, 3), (86, true, 5), (88, true, 16), (89, true, 16), (91, true, 16), (92, true, 16), (93, true, 16), (95, true, 64), (98, true, 16), (99, false, 144), (100, true, 16), (102, true, 32), (104, false, 48), (105, true, 16), (106, true, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse367_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf735 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse367)
    (cert := [(0, true, 22), (1, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 22), (9, true, 14), (11, true, 6), (13, true, 8), (14, true, 11), (16, true, 11), (17, true, 11), (19, true, 8), (20, true, 6), (22, true, 12), (23, true, 2), (25, true, 14), (26, true, 12), (27, true, 2), (28, true, 22), (30, true, 22), (32, true, 140), (33, true, 22), (34, true, 22), (35, true, 22), (36, true, 14), (38, true, 22), (39, true, 22), (40, true, 11), (42, true, 11), (44, true, 11), (45, true, 14), (47, true, 10), (48, true, 4), (49, true, 14), (50, true, 14), (52, true, 11), (54, true, 11), (55, true, 11), (57, true, 14), (58, true, 14), (59, true, 14), (60, true, 14), (61, true, 11), (62, true, 11), (63, true, 11), (66, true, 14), (68, true, 22), (69, true, 11), (73, true, 11), (74, true, 22), (77, true, 14), (78, true, 14), (80, true, 10), (81, true, 4), (83, true, 14), (84, true, 14), (86, true, 3), (87, true, 8), (88, true, 22), (89, true, 22), (90, true, 22), (91, true, 22), (92, true, 22), (93, true, 22), (95, true, 22), (98, true, 22), (99, false, 140), (100, true, 22), (102, true, 44), (104, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse367_subset r hr


end ProofLab.Erdos1011N41
