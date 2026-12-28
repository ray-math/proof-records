import ProofLab.Erdos1011N41S10A5L5R127J101T5Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse7)
    (cert := [(7, true, 10), (10, true, 5), (11, true, 5), (12, true, 7), (13, true, 3), (14, true, 4), (15, true, 4), (16, true, 1), (17, true, 1), (18, true, 8), (19, true, 1), (20, true, 1), (32, true, 10), (35, true, 100), (36, true, 10), (37, true, 10), (39, true, 10), (44, true, 10), (46, true, 4), (47, true, 3), (48, true, 3), (50, true, 10), (58, true, 20), (60, true, 3), (63, true, 23), (65, true, 10), (67, true, 20), (68, true, 10), (78, true, 5), (84, false, 10), (89, false, 100)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse7_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse7)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (8, true, 18), (9, true, 18), (10, true, 22), (13, true, 22), (16, true, 22), (21, true, 18), (22, true, 18), (23, true, 4), (24, true, 4), (25, true, 6), (26, true, 4), (27, true, 4), (28, true, 14), (29, true, 158), (30, true, 22), (31, true, 66), (33, true, 22), (34, true, 18), (36, true, 22), (37, true, 22), (38, true, 44), (40, true, 18), (41, true, 18), (42, true, 18), (43, true, 18), (45, true, 22), (47, true, 22), (49, true, 22), (51, true, 18), (52, true, 18), (53, true, 18), (54, true, 2), (55, true, 4), (56, true, 12), (57, true, 22), (58, true, 22), (59, true, 18), (61, true, 22), (62, true, 22), (64, true, 22), (66, true, 44), (68, true, 22), (69, true, 18), (70, true, 4), (71, true, 14), (72, true, 18), (73, true, 18), (74, true, 8), (75, true, 10), (76, true, 7), (77, true, 4), (79, true, 22), (80, true, 22), (81, true, 22), (82, true, 22), (85, false, 158), (86, true, 22), (87, true, 22), (88, true, 66), (90, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse7_subset r hr


end ProofLab.Erdos1011N41
