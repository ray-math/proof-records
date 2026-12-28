import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse423

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf846 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse423)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (4, true, 10), (5, true, 10), (7, true, 10), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (14, true, 5), (15, true, 5), (16, true, 5), (17, true, 4), (19, true, 4), (20, true, 2), (21, true, 2), (22, true, 4), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 10), (30, true, 10), (34, true, 10), (35, true, 10), (37, true, 6), (38, true, 4), (39, true, 5), (40, true, 5), (41, true, 5), (42, true, 4), (44, true, 4), (46, true, 2), (47, true, 2), (49, true, 4), (51, true, 5), (52, true, 5), (53, true, 5), (54, true, 4), (55, true, 2), (56, true, 2), (58, true, 4), (60, true, 4), (62, true, 5), (63, true, 5), (64, true, 5), (66, true, 4), (67, true, 5), (68, true, 10), (69, true, 5), (70, true, 5), (71, true, 5), (72, true, 4), (73, true, 4), (74, true, 2), (75, true, 2), (77, true, 4), (79, true, 4), (82, true, 4), (83, true, 1), (84, true, 10), (85, true, 10), (86, true, 10), (87, true, 10), (88, true, 10), (91, true, 30), (92, true, 10), (94, true, 10), (95, true, 10), (96, true, 10), (97, true, 10), (99, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse423_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf847 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse423)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 12), (10, true, 4), (13, true, 16), (14, true, 11), (15, true, 11), (16, true, 11), (17, true, 12), (18, true, 4), (19, true, 16), (20, true, 2), (21, true, 14), (22, true, 6), (23, true, 4), (24, true, 6), (26, true, 22), (27, true, 22), (28, true, 22), (29, true, 22), (31, true, 22), (32, true, 22), (33, true, 22), (34, true, 22), (36, true, 138), (38, true, 16), (39, true, 11), (40, true, 11), (41, true, 11), (42, true, 10), (43, true, 6), (45, true, 16), (48, true, 16), (50, true, 16), (51, true, 11), (52, true, 11), (53, true, 11), (54, true, 16), (57, true, 16), (59, true, 16), (61, true, 16), (62, true, 11), (63, true, 11), (64, true, 11), (65, true, 6), (66, true, 10), (67, true, 11), (68, true, 22), (69, true, 11), (70, true, 11), (71, true, 11), (72, true, 16), (73, true, 16), (76, true, 16), (78, true, 16), (80, true, 16), (81, true, 5), (82, true, 6), (84, true, 22), (86, true, 22), (87, true, 22), (88, true, 22), (91, true, 66), (92, true, 22), (94, true, 22), (98, true, 66), (99, false, 138)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse423_subset r hr


end ProofLab.Erdos1011N41
