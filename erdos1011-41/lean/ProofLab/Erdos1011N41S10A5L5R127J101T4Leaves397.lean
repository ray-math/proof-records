import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse397

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf794 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse397)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 7), (9, true, 1), (10, true, 6), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 7), (15, true, 7), (17, true, 1), (18, true, 6), (20, true, 6), (21, true, 1), (22, true, 20), (23, true, 20), (24, true, 20), (25, true, 20), (26, true, 20), (30, true, 13), (31, true, 7), (32, true, 10), (35, true, 10), (36, true, 10), (38, true, 20), (39, true, 20), (40, true, 20), (41, true, 7), (42, true, 7), (44, true, 7), (46, true, 7), (48, true, 10), (49, true, 10), (51, true, 10), (52, true, 3), (53, true, 4), (54, true, 7), (56, true, 7), (58, true, 7), (61, true, 20), (62, true, 10), (63, true, 5), (65, true, 2), (66, true, 20), (67, true, 10), (70, true, 10), (71, true, 20), (72, true, 1), (73, true, 6), (74, true, 7), (75, true, 7), (77, true, 7), (79, true, 7), (82, true, 7), (83, true, 3), (84, true, 20), (85, true, 20), (86, true, 20), (87, true, 20), (89, true, 20), (91, true, 60), (92, true, 20), (93, true, 60), (95, true, 13)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse397_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf795 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse397)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 4), (8, true, 10), (10, true, 14), (11, true, 11), (12, true, 11), (13, true, 11), (14, true, 14), (15, true, 8), (16, true, 6), (18, true, 6), (19, true, 8), (20, true, 14), (22, true, 22), (23, true, 22), (24, true, 22), (25, true, 22), (26, true, 22), (27, true, 22), (28, true, 22), (29, true, 118), (31, true, 14), (33, true, 11), (34, true, 11), (37, true, 11), (38, true, 22), (41, true, 14), (43, true, 14), (45, true, 14), (47, true, 14), (48, true, 11), (50, true, 11), (51, true, 11), (52, true, 6), (53, true, 8), (55, true, 14), (57, true, 14), (59, true, 14), (60, true, 11), (61, true, 22), (63, true, 8), (64, true, 4), (65, true, 2), (66, true, 11), (67, true, 11), (68, true, 11), (69, true, 11), (70, true, 11), (71, true, 11), (73, true, 14), (74, true, 14), (76, true, 14), (78, true, 14), (80, true, 14), (81, true, 3), (82, true, 8), (84, true, 22), (85, true, 22), (86, true, 22), (87, true, 22), (89, true, 22), (91, true, 22), (92, true, 22), (93, true, 66), (94, true, 44), (95, false, 118)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse397_subset r hr


end ProofLab.Erdos1011N41
