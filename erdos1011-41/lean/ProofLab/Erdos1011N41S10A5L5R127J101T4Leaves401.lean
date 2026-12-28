import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse401

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf802 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse401)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 6), (4, true, 10), (7, true, 10), (8, true, 4), (9, true, 10), (11, true, 10), (12, true, 10), (16, true, 2), (17, true, 4), (20, true, 6), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 2), (25, true, 4), (28, true, 6), (29, true, 6), (32, true, 6), (34, true, 50), (35, true, 10), (36, true, 10), (40, true, 6), (41, true, 10), (42, true, 74), (45, true, 10), (46, true, 10), (47, true, 6), (48, true, 6), (51, true, 6), (52, true, 6), (53, true, 54), (54, true, 64), (56, true, 10), (58, true, 10), (59, true, 6), (60, true, 6), (61, true, 6), (63, true, 6), (64, true, 20), (66, true, 6), (68, true, 10), (69, true, 10), (70, true, 10), (72, true, 10), (73, true, 10), (75, true, 10), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 6), (80, true, 6), (83, true, 6), (84, true, 2), (85, true, 4), (86, true, 1), (87, true, 4), (88, true, 10), (89, true, 10), (90, true, 10), (91, true, 4), (92, true, 10), (93, true, 10), (96, true, 20), (97, false, 50), (101, true, 54), (102, true, 74), (103, false, 74)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse401_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf803 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse401)
    (cert := [(0, true, 22), (2, true, 22), (5, true, 22), (6, true, 22), (9, true, 22), (10, true, 22), (13, true, 22), (14, true, 22), (15, true, 14), (18, true, 2), (19, true, 8), (20, true, 4), (21, true, 22), (22, true, 22), (23, true, 22), (26, true, 14), (27, true, 14), (30, true, 14), (31, true, 8), (33, true, 6), (34, true, 118), (35, true, 22), (36, true, 22), (37, true, 154), (38, true, 66), (39, true, 44), (40, true, 14), (41, true, 22), (43, true, 66), (44, true, 132), (46, true, 22), (47, true, 14), (48, true, 14), (49, true, 8), (50, true, 6), (52, true, 14), (53, true, 22), (55, true, 66), (56, true, 22), (57, true, 22), (59, true, 14), (60, true, 14), (61, true, 2), (62, true, 12), (63, true, 14), (65, true, 44), (66, true, 14), (67, true, 44), (71, true, 22), (74, true, 44), (75, true, 22), (78, true, 14), (79, true, 14), (81, true, 6), (82, true, 8), (83, true, 14), (85, true, 14), (86, true, 3), (87, true, 8), (88, true, 22), (89, true, 22), (90, true, 22), (91, true, 22), (92, true, 22), (93, true, 22), (96, true, 198), (97, false, 118), (98, false, 44), (99, true, 66), (101, true, 22), (102, true, 66), (103, true, 44), (104, false, 154)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse401_subset r hr


end ProofLab.Erdos1011N41
