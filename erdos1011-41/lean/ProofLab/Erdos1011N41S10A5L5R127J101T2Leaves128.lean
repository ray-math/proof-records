import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse128

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf256 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse128)
    (cert := [(0, true, 22), (1, true, 22), (5, true, 22), (7, true, 22), (8, true, 22), (9, true, 4), (11, true, 10), (12, true, 6), (13, true, 8), (14, true, 11), (16, true, 11), (17, true, 11), (19, true, 4), (20, true, 10), (22, true, 14), (23, true, 6), (24, true, 8), (26, true, 14), (28, true, 118), (31, true, 22), (32, true, 22), (33, true, 22), (34, true, 22), (35, true, 14), (36, true, 22), (38, true, 11), (39, true, 22), (40, true, 22), (41, true, 11), (43, true, 11), (45, true, 11), (46, true, 14), (47, true, 14), (48, true, 14), (49, true, 2), (50, true, 12), (52, true, 11), (55, true, 11), (56, true, 11), (57, true, 22), (58, true, 11), (59, true, 22), (60, true, 14), (61, true, 14), (62, true, 14), (63, true, 14), (65, true, 11), (66, true, 11), (67, true, 11), (69, true, 14), (70, true, 11), (71, true, 11), (72, true, 11), (74, true, 11), (76, true, 11), (77, true, 11), (80, true, 14), (81, true, 8), (82, true, 6), (84, true, 14), (86, true, 14), (89, true, 14), (93, true, 3), (94, true, 8), (95, true, 22), (96, true, 22), (97, true, 22), (98, true, 22), (99, true, 22), (100, true, 22), (101, false, 118), (105, true, 22), (108, true, 11), (110, true, 55), (112, true, 44), (115, true, 44), (116, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse128_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf257 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse128)
    (cert := [(0, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 22), (10, true, 6), (11, true, 8), (13, true, 14), (15, true, 22), (16, true, 22), (18, true, 22), (19, true, 8), (21, true, 6), (22, true, 14), (24, true, 6), (25, true, 8), (27, true, 14), (28, true, 118), (29, true, 22), (30, true, 22), (31, true, 22), (35, true, 14), (36, true, 22), (37, true, 22), (42, true, 22), (43, true, 22), (44, true, 110), (45, true, 22), (46, true, 14), (47, true, 14), (48, true, 14), (51, true, 14), (53, true, 22), (54, true, 110), (56, true, 22), (59, true, 66), (60, true, 14), (61, true, 14), (62, true, 14), (64, true, 14), (68, true, 44), (69, true, 14), (70, true, 44), (73, true, 22), (75, true, 22), (78, true, 22), (79, true, 22), (80, true, 14), (82, true, 12), (83, true, 2), (84, true, 14), (85, true, 10), (87, true, 4), (88, true, 10), (90, true, 4), (91, true, 3), (92, true, 8), (95, true, 22), (97, true, 22), (98, true, 22), (99, true, 22), (100, true, 22), (101, false, 118), (102, true, 22), (105, true, 22), (108, true, 132), (110, true, 66), (111, true, 22), (112, true, 22), (115, false, 132)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse128_subset r hr


end ProofLab.Erdos1011N41
