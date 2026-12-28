import ProofLab.Erdos1011N41S10A5L5R127J101T6Sparse24

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf48 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse24)
    (cert := [(0, true, 154), (1, true, 22), (3, true, 154), (4, true, 132), (5, true, 154), (6, true, 154), (7, true, 154), (8, true, 154), (9, true, 28), (10, true, 98), (11, true, 42), (12, true, 84), (13, true, 88), (14, true, 88), (15, true, 88), (17, true, 14), (18, true, 112), (19, true, 126), (20, true, 70), (21, true, 56), (22, true, 84), (23, true, 42), (24, true, 154), (25, true, 154), (26, true, 154), (27, true, 154), (28, true, 1260), (30, true, 126), (33, true, 88), (34, true, 22), (35, true, 66), (36, true, 88), (38, true, 126), (39, true, 126), (41, true, 126), (42, true, 126), (44, true, 88), (45, true, 88), (46, true, 88), (48, true, 126), (49, true, 126), (51, true, 126), (52, true, 126), (54, true, 66), (55, true, 66), (57, true, 66), (58, true, 44), (59, true, 28), (61, true, 98), (62, true, 132), (63, true, 44), (64, true, 66), (65, true, 22), (66, true, 66), (67, true, 66), (68, true, 66), (69, true, 44), (70, true, 22), (73, true, 126), (76, true, 126), (77, true, 28), (78, true, 70), (79, true, 28), (81, true, 126), (82, true, 126), (84, true, 11), (85, true, 49), (86, true, 17), (88, true, 154), (89, true, 154), (90, true, 154), (91, true, 154), (92, true, 154), (95, true, 462), (96, true, 154), (98, false, 1260)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse24_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf49 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse24)
    (cert := [(0, true, 14), (1, true, 4), (2, true, 14), (3, true, 14), (4, true, 10), (6, true, 14), (7, true, 14), (8, true, 14), (9, true, 2), (10, true, 4), (11, true, 4), (12, true, 2), (13, true, 9), (14, true, 9), (15, true, 4), (16, true, 5), (17, true, 6), (19, true, 6), (20, true, 2), (21, true, 4), (22, true, 6), (24, true, 14), (25, true, 14), (26, true, 14), (27, true, 14), (29, true, 14), (31, true, 6), (32, true, 1), (33, true, 8), (34, true, 3), (35, true, 6), (36, true, 9), (37, true, 6), (39, true, 6), (40, true, 6), (43, true, 6), (44, true, 9), (45, true, 9), (46, true, 9), (47, true, 6), (49, true, 6), (50, true, 6), (53, true, 6), (54, true, 4), (55, true, 5), (56, true, 14), (60, true, 6), (62, true, 11), (63, true, 1), (64, true, 11), (65, true, 4), (66, true, 10), (67, true, 5), (68, true, 5), (69, true, 3), (70, true, 4), (71, true, 2), (72, true, 4), (74, true, 4), (75, true, 2), (77, true, 4), (78, true, 2), (80, true, 4), (81, true, 2), (83, true, 6), (84, true, 2), (86, true, 4), (87, true, 1), (88, true, 14), (89, true, 14), (91, true, 14), (92, true, 14), (95, true, 42), (96, true, 14), (98, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse24_subset r hr


end ProofLab.Erdos1011N41
