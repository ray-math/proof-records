import ProofLab.Erdos1011N41S10A5L5R127J101T6Sparse19

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse19)
    (cert := [(0, true, 154), (1, true, 154), (3, true, 110), (5, true, 154), (7, true, 154), (9, true, 44), (10, true, 154), (11, true, 154), (12, true, 70), (13, true, 42), (15, true, 112), (16, true, 99), (17, true, 99), (19, true, 55), (20, true, 44), (21, true, 70), (22, true, 42), (23, true, 28), (24, true, 84), (25, true, 112), (26, true, 28), (27, true, 84), (28, true, 154), (30, true, 154), (31, true, 1120), (33, true, 154), (34, true, 112), (37, true, 99), (38, true, 99), (39, true, 99), (42, true, 112), (43, true, 112), (45, true, 112), (47, true, 112), (49, true, 99), (50, true, 55), (51, true, 44), (53, true, 99), (55, true, 112), (56, true, 42), (57, true, 70), (60, true, 112), (62, true, 112), (63, true, 55), (64, true, 154), (66, true, 44), (67, true, 112), (70, true, 154), (71, true, 11), (72, true, 66), (73, true, 11), (74, true, 11), (76, true, 44), (77, true, 154), (78, true, 55), (80, true, 44), (81, true, 44), (84, true, 112), (86, true, 112), (87, true, 42), (88, true, 70), (89, true, 28), (90, true, 84), (94, true, 112), (96, true, 22), (98, true, 35), (99, true, 20), (100, true, 154), (101, true, 154), (102, true, 154), (104, true, 154), (105, true, 154), (107, true, 154), (110, true, 154), (111, false, 1120), (112, true, 154)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse19_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse19)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 7), (4, true, 20), (5, true, 7), (6, true, 13), (8, true, 13), (9, true, 20), (10, true, 20), (11, true, 20), (13, true, 7), (14, true, 7), (16, true, 20), (17, true, 16), (18, true, 4), (20, true, 20), (21, true, 7), (24, true, 7), (25, true, 7), (27, true, 7), (28, true, 20), (29, true, 93), (30, true, 20), (32, true, 20), (35, true, 7), (36, true, 20), (38, true, 20), (39, true, 20), (40, true, 2), (41, true, 5), (43, true, 7), (44, true, 7), (46, true, 7), (48, true, 20), (50, true, 8), (51, true, 4), (52, true, 8), (53, true, 20), (54, true, 7), (58, true, 7), (59, true, 7), (61, true, 7), (65, true, 40), (67, true, 6), (68, true, 1), (69, true, 4), (70, true, 24), (73, true, 20), (75, true, 20), (77, true, 20), (79, true, 4), (80, true, 16), (81, true, 20), (82, true, 6), (83, true, 1), (85, true, 7), (87, true, 4), (88, true, 3), (91, true, 4), (92, true, 3), (93, true, 5), (95, true, 2), (96, true, 7), (97, true, 3), (100, true, 20), (101, true, 20), (103, true, 13), (104, true, 20), (105, true, 20), (107, true, 20), (110, true, 20), (111, true, 20), (112, false, 93)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse19_subset r hr


end ProofLab.Erdos1011N41
