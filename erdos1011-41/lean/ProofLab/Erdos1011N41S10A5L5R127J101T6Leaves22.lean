import ProofLab.Erdos1011N41S10A5L5R127J101T6Sparse22

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf44 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse22)
    (cert := [(0, true, 42), (1, true, 42), (3, true, 42), (7, true, 21), (9, true, 42), (10, true, 42), (11, true, 21), (14, true, 42), (15, true, 11), (16, true, 5), (17, true, 16), (18, true, 21), (21, true, 21), (22, true, 21), (23, true, 16), (25, true, 16), (29, true, 16), (32, true, 10), (33, true, 6), (35, true, 42), (36, true, 42), (38, true, 42), (39, true, 42), (40, true, 42), (41, true, 42), (43, true, 16), (45, true, 21), (46, true, 21), (47, true, 21), (52, true, 16), (53, true, 15), (55, true, 1), (56, true, 10), (57, true, 6), (59, true, 16), (61, true, 21), (62, true, 21), (63, true, 21), (65, true, 16), (66, true, 11), (67, true, 5), (70, true, 10), (71, true, 6), (73, true, 16), (75, true, 42), (77, true, 21), (79, true, 16), (81, true, 21), (83, true, 42), (84, true, 42), (85, true, 21), (87, true, 12), (88, true, 4), (90, true, 16), (92, true, 3), (94, true, 13), (95, true, 16), (97, true, 16), (100, true, 16), (101, true, 5), (102, true, 42), (103, true, 42), (104, true, 42), (105, true, 42), (106, true, 42), (108, true, 42), (111, true, 42), (113, true, 42), (114, true, 126)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse22_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf45 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse22)
    (cert := [(2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (8, true, 22), (12, true, 22), (13, true, 22), (14, true, 22), (16, true, 16), (17, true, 16), (19, true, 11), (20, true, 11), (22, true, 11), (23, true, 10), (24, true, 6), (25, true, 8), (26, true, 8), (27, true, 2), (28, true, 14), (30, true, 6), (31, true, 4), (34, true, 6), (35, true, 22), (37, true, 182), (42, true, 16), (44, true, 11), (46, true, 11), (47, true, 11), (48, true, 22), (49, true, 22), (50, true, 22), (51, true, 16), (54, true, 16), (57, true, 16), (58, true, 16), (60, true, 11), (62, true, 11), (63, true, 11), (64, true, 16), (68, true, 16), (69, true, 16), (72, true, 16), (74, true, 11), (76, true, 11), (78, true, 11), (80, true, 16), (82, true, 22), (83, true, 11), (84, true, 22), (85, true, 11), (86, true, 16), (89, true, 16), (91, true, 4), (93, true, 6), (94, true, 6), (96, true, 16), (98, true, 16), (99, true, 5), (100, true, 6), (103, true, 22), (104, true, 22), (105, true, 22), (106, true, 22), (108, true, 22), (110, true, 66), (111, false, 182)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse22_subset r hr


end ProofLab.Erdos1011N41
