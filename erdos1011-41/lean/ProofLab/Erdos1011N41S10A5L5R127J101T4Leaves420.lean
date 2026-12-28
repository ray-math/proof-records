import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse420

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf840 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(805, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(805, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse420)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (8, true, 16), (10, true, 16), (11, true, 11), (12, true, 11), (13, true, 11), (14, true, 16), (15, true, 6), (16, true, 4), (17, true, 6), (18, true, 10), (19, true, 6), (20, true, 10), (21, true, 6), (22, true, 22), (23, true, 22), (24, true, 22), (25, true, 22), (26, true, 22), (27, true, 22), (28, true, 11), (29, true, 22), (30, true, 138), (33, true, 16), (34, true, 11), (35, true, 11), (36, true, 22), (37, true, 12), (38, true, 4), (40, true, 16), (42, true, 16), (44, true, 16), (45, true, 11), (46, true, 11), (47, true, 11), (48, true, 16), (50, true, 16), (52, true, 16), (54, true, 16), (55, true, 11), (56, true, 11), (57, true, 11), (58, true, 16), (59, true, 11), (60, true, 11), (61, true, 11), (62, true, 11), (63, true, 22), (64, true, 16), (65, true, 8), (66, true, 2), (67, true, 6), (69, true, 16), (71, true, 16), (74, true, 16), (75, true, 5), (76, true, 6), (78, true, 22), (79, true, 22), (80, true, 22), (81, true, 22), (84, true, 66), (85, true, 22), (87, true, 22), (89, true, 22), (91, true, 33), (92, true, 11), (94, false, 138)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse420_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf841 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(805, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(805, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse420)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 2), (8, true, 2), (9, true, 4), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 4), (15, true, 2), (16, true, 2), (18, true, 4), (20, true, 2), (21, true, 2), (22, true, 10), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 5), (29, true, 6), (31, true, 10), (32, true, 4), (34, true, 5), (35, true, 5), (36, true, 10), (37, true, 2), (38, true, 2), (39, true, 4), (41, true, 4), (43, true, 4), (45, true, 5), (46, true, 5), (47, true, 5), (48, true, 4), (49, true, 4), (51, true, 4), (53, true, 4), (55, true, 5), (56, true, 5), (57, true, 5), (58, true, 4), (59, true, 5), (60, true, 5), (61, true, 5), (62, true, 5), (63, true, 10), (64, true, 4), (67, true, 4), (68, true, 4), (70, true, 4), (72, true, 2), (73, true, 2), (76, true, 4), (77, true, 1), (78, true, 10), (79, true, 10), (80, true, 10), (81, true, 10), (84, true, 30), (85, true, 10), (87, true, 6), (89, true, 10), (91, true, 15), (92, true, 5), (94, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse420_subset r hr


end ProofLab.Erdos1011N41
