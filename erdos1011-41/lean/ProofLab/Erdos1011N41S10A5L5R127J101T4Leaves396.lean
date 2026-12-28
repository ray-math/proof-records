import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse396

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf792 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse396)
    (cert := [(3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (8, true, 20), (9, true, 20), (10, true, 7), (12, true, 7), (15, true, 10), (16, true, 10), (18, true, 10), (19, true, 1), (20, true, 6), (23, true, 7), (24, true, 2), (25, true, 5), (29, true, 5), (30, true, 2), (31, true, 13), (32, true, 20), (36, true, 20), (37, true, 20), (38, true, 20), (39, true, 20), (41, true, 20), (42, true, 7), (44, true, 10), (45, true, 10), (47, true, 10), (48, true, 20), (50, true, 20), (51, true, 7), (52, true, 7), (54, true, 7), (56, true, 3), (57, true, 4), (59, true, 10), (61, true, 10), (62, true, 10), (63, true, 7), (66, true, 7), (68, true, 7), (70, true, 7), (72, true, 10), (73, true, 20), (75, true, 4), (76, true, 3), (79, true, 20), (80, true, 10), (81, true, 10), (82, true, 20), (84, true, 7), (85, true, 7), (87, true, 7), (89, true, 7), (91, true, 1), (92, true, 6), (95, true, 7), (96, true, 3), (97, true, 20), (98, true, 20), (99, true, 20), (100, true, 20), (101, true, 20), (103, true, 13), (105, true, 40), (106, true, 20), (108, true, 40), (109, true, 40), (110, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse396_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf793 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse396)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (10, true, 4), (11, true, 10), (13, true, 14), (14, true, 11), (17, true, 11), (18, true, 11), (20, true, 14), (21, true, 8), (22, true, 6), (26, true, 6), (27, true, 8), (28, true, 14), (31, true, 22), (32, true, 22), (33, true, 22), (34, true, 22), (35, true, 22), (40, true, 118), (43, true, 14), (44, true, 11), (46, true, 11), (47, true, 11), (48, true, 22), (49, true, 22), (50, true, 22), (51, true, 14), (53, true, 14), (55, true, 14), (58, true, 14), (59, true, 11), (60, true, 11), (62, true, 11), (64, true, 6), (65, true, 8), (67, true, 14), (69, true, 14), (71, true, 14), (73, true, 22), (74, true, 11), (75, true, 8), (76, true, 4), (77, true, 2), (78, true, 22), (79, true, 11), (81, true, 11), (83, true, 22), (84, true, 14), (86, true, 14), (88, true, 14), (90, true, 14), (93, true, 14), (94, true, 3), (95, true, 8), (98, true, 22), (99, true, 22), (100, true, 22), (101, true, 22), (103, true, 22), (105, true, 66), (106, true, 22), (107, true, 66), (109, false, 118)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse396_subset r hr


end ProofLab.Erdos1011N41
