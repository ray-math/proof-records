import ProofLab.Erdos1011N41S10A5L5R127J101T5Sparse13

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse13)
    (cert := [(7, true, 10), (12, true, 5), (13, true, 5), (14, true, 7), (15, true, 3), (16, true, 4), (17, true, 4), (18, true, 1), (19, true, 1), (20, true, 8), (21, true, 1), (22, true, 1), (34, true, 10), (37, true, 100), (38, true, 10), (39, true, 10), (41, true, 10), (46, true, 10), (48, true, 4), (49, true, 3), (50, true, 3), (52, true, 10), (59, true, 20), (61, true, 3), (64, true, 23), (66, true, 10), (68, true, 20), (69, true, 10), (78, true, 5), (84, false, 10), (89, false, 100)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse13_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse13)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (8, true, 4), (9, true, 14), (10, true, 6), (11, true, 12), (12, true, 22), (15, true, 22), (18, true, 22), (23, true, 18), (24, true, 18), (25, true, 14), (26, true, 4), (27, true, 8), (28, true, 4), (29, true, 4), (30, true, 2), (31, true, 22), (32, true, 158), (33, true, 66), (35, true, 22), (36, true, 18), (38, true, 22), (39, true, 22), (40, true, 44), (42, true, 18), (43, true, 18), (44, true, 18), (45, true, 18), (47, true, 22), (49, true, 22), (51, true, 22), (53, true, 18), (54, true, 18), (55, true, 10), (56, true, 8), (57, true, 18), (58, true, 22), (59, true, 22), (60, true, 18), (62, true, 22), (63, true, 22), (65, true, 22), (67, true, 44), (69, true, 22), (70, true, 18), (71, true, 18), (72, true, 4), (73, true, 14), (74, true, 18), (75, true, 18), (76, true, 7), (77, true, 4), (79, true, 22), (80, true, 22), (81, true, 22), (82, true, 22), (85, true, 22), (86, false, 158), (87, true, 22), (88, true, 66), (90, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse13_subset r hr


end ProofLab.Erdos1011N41
