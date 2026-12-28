import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse394

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf788 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse394)
    (cert := [(2, true, 22), (4, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (11, true, 22), (13, true, 6), (14, true, 8), (15, true, 14), (17, true, 11), (18, true, 11), (19, true, 11), (22, true, 14), (24, true, 14), (25, true, 6), (26, true, 8), (27, true, 14), (28, true, 22), (29, true, 22), (30, true, 22), (31, true, 22), (32, true, 140), (35, true, 14), (37, true, 11), (38, true, 11), (40, true, 11), (41, true, 22), (42, true, 22), (43, true, 22), (44, true, 14), (46, true, 14), (48, true, 14), (50, true, 14), (51, true, 11), (53, true, 11), (54, true, 11), (56, true, 8), (58, true, 6), (60, true, 14), (62, true, 14), (64, true, 14), (65, true, 11), (66, true, 22), (68, true, 2), (69, true, 12), (70, true, 22), (71, true, 11), (74, true, 11), (75, true, 22), (77, true, 14), (78, true, 4), (79, true, 8), (80, true, 2), (82, true, 14), (85, true, 14), (88, true, 14), (89, true, 3), (90, true, 8), (91, true, 22), (92, true, 22), (93, true, 22), (94, true, 22), (95, true, 22), (96, true, 22), (98, true, 22), (100, true, 66), (101, true, 22), (103, true, 44), (105, false, 140)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse394_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf789 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse394)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (3, true, 5), (5, true, 10), (6, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (12, true, 6), (15, true, 6), (16, true, 5), (18, true, 5), (20, true, 5), (21, true, 6), (23, true, 6), (25, true, 6), (27, true, 6), (28, true, 70), (29, true, 4), (30, true, 10), (31, true, 10), (33, true, 10), (34, true, 6), (36, true, 60), (37, true, 5), (39, true, 5), (40, true, 5), (41, true, 10), (42, true, 10), (43, true, 70), (44, true, 6), (45, true, 6), (47, true, 6), (49, true, 6), (51, true, 5), (52, true, 5), (55, true, 5), (56, true, 4), (57, true, 2), (59, true, 6), (61, true, 6), (63, true, 6), (66, true, 5), (67, true, 10), (68, true, 6), (70, true, 10), (72, true, 5), (73, true, 5), (74, true, 5), (75, true, 5), (76, true, 6), (78, true, 4), (80, true, 2), (81, true, 6), (83, true, 2), (84, true, 4), (86, true, 2), (87, true, 4), (89, true, 1), (90, true, 4), (91, true, 10), (92, true, 10), (93, true, 10), (95, true, 10), (96, true, 10), (98, true, 70), (100, true, 90), (101, true, 4), (103, true, 20), (105, true, 10), (106, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse394_subset r hr


end ProofLab.Erdos1011N41
