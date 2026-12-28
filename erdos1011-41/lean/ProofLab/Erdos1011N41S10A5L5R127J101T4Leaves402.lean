import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse402

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf804 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse402)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (6, true, 22), (8, true, 22), (9, true, 22), (13, true, 20), (15, true, 20), (16, true, 22), (18, true, 22), (19, true, 22), (20, true, 2), (21, true, 16), (23, true, 2), (24, true, 4), (26, true, 8), (27, true, 6), (29, true, 2), (31, true, 20), (32, true, 14), (33, true, 4), (34, true, 2), (35, true, 178), (36, true, 22), (37, true, 22), (40, true, 20), (42, true, 22), (44, true, 22), (45, true, 22), (46, true, 66), (47, true, 20), (48, true, 20), (49, true, 18), (50, true, 2), (51, true, 20), (53, true, 22), (55, true, 22), (56, true, 44), (58, true, 20), (59, true, 20), (60, true, 20), (61, true, 20), (64, true, 44), (65, true, 20), (66, true, 22), (68, true, 22), (69, true, 22), (71, true, 44), (74, true, 22), (75, true, 18), (77, true, 2), (78, true, 20), (79, true, 20), (82, true, 20), (85, true, 20), (86, true, 9), (87, true, 2), (88, true, 22), (91, true, 22), (92, true, 22), (93, true, 22), (96, true, 44), (97, false, 178), (100, true, 66), (105, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse402_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf805 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse402)
    (cert := [(0, true, 22), (2, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (10, true, 22), (11, true, 22), (12, true, 8), (13, true, 6), (14, true, 14), (17, true, 22), (18, true, 22), (19, true, 22), (22, true, 14), (24, true, 8), (25, true, 2), (28, true, 4), (30, true, 14), (32, true, 14), (35, true, 118), (36, true, 22), (37, true, 22), (38, true, 154), (39, true, 44), (40, true, 14), (41, true, 44), (43, true, 22), (45, true, 22), (46, true, 22), (47, true, 14), (48, true, 14), (50, true, 14), (51, true, 14), (52, true, 154), (53, true, 22), (54, true, 132), (57, true, 22), (58, true, 14), (59, true, 14), (60, true, 14), (61, true, 14), (62, true, 22), (63, true, 22), (65, true, 14), (67, true, 44), (70, true, 22), (72, true, 22), (73, true, 22), (74, true, 22), (76, true, 6), (77, true, 8), (78, true, 14), (80, true, 6), (81, true, 8), (82, true, 14), (83, true, 8), (84, true, 6), (86, true, 3), (87, true, 8), (88, true, 22), (89, true, 22), (90, true, 22), (91, true, 22), (92, true, 22), (93, true, 22), (96, true, 198), (97, false, 118), (98, false, 44), (100, true, 22), (101, true, 154), (102, true, 22), (106, false, 154)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse402_subset r hr


end ProofLab.Erdos1011N41
