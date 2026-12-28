import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse395

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf790 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse395)
    (cert := [(1, true, 2), (2, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 2), (9, true, 4), (10, true, 4), (12, true, 1), (13, true, 1), (14, true, 2), (16, true, 2), (18, true, 2), (19, true, 1), (20, true, 1), (23, true, 1), (25, true, 1), (27, true, 3), (28, true, 4), (29, true, 4), (33, true, 4), (34, true, 1), (36, true, 4), (37, true, 4), (38, true, 2), (40, true, 2), (41, true, 2), (42, true, 4), (43, true, 4), (44, true, 4), (46, true, 1), (47, true, 1), (49, true, 1), (51, true, 1), (53, true, 2), (54, true, 2), (57, true, 2), (58, true, 1), (60, true, 1), (62, true, 1), (64, true, 1), (66, true, 2), (68, true, 4), (70, true, 1), (72, true, 4), (74, true, 2), (75, true, 2), (76, true, 2), (77, true, 2), (79, true, 1), (82, true, 1), (83, true, 1), (85, true, 1), (87, true, 1), (90, true, 1), (91, true, 1), (92, true, 4), (93, true, 4), (94, true, 4), (96, true, 4), (97, true, 4), (101, true, 12), (102, true, 3), (104, true, 8), (106, true, 4), (107, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse395_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf791 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse395)
    (cert := [(0, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (9, true, 22), (10, true, 22), (11, true, 6), (12, true, 8), (13, true, 14), (15, true, 11), (16, true, 11), (17, true, 11), (19, true, 14), (21, true, 14), (22, true, 6), (24, true, 8), (25, true, 14), (26, true, 22), (27, true, 22), (28, true, 22), (29, true, 22), (30, true, 22), (31, true, 22), (32, true, 118), (35, true, 14), (38, true, 11), (39, true, 11), (41, true, 11), (42, true, 22), (44, true, 22), (45, true, 14), (48, true, 14), (50, true, 14), (52, true, 14), (53, true, 11), (55, true, 11), (56, true, 11), (58, true, 8), (59, true, 6), (61, true, 14), (63, true, 14), (65, true, 14), (66, true, 11), (67, true, 22), (69, true, 2), (71, true, 12), (72, true, 22), (73, true, 11), (76, true, 11), (77, true, 22), (78, true, 14), (80, true, 4), (81, true, 8), (82, true, 2), (84, true, 14), (86, true, 14), (88, true, 14), (89, true, 3), (90, true, 8), (92, true, 22), (94, true, 22), (95, true, 22), (96, true, 22), (97, true, 22), (99, true, 22), (101, true, 44), (102, true, 22), (104, true, 44), (105, true, 44), (106, false, 118)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse395_subset r hr


end ProofLab.Erdos1011N41
