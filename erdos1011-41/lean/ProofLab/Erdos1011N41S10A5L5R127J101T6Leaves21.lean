import ProofLab.Erdos1011N41S10A5L5R127J101T6Sparse21

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse21)
    (cert := [(0, true, 70), (1, true, 70), (2, true, 70), (6, true, 60), (7, true, 70), (10, true, 10), (11, true, 70), (12, true, 70), (13, true, 14), (14, true, 14), (15, true, 14), (16, true, 14), (18, true, 40), (20, true, 40), (21, true, 20), (22, true, 20), (23, true, 28), (24, true, 28), (28, true, 14), (29, true, 14), (30, true, 28), (33, true, 42), (34, true, 70), (35, true, 70), (36, true, 70), (37, true, 70), (38, true, 70), (42, true, 28), (43, true, 40), (45, true, 20), (46, true, 20), (47, true, 40), (48, true, 28), (50, true, 28), (52, true, 14), (53, true, 14), (54, true, 28), (56, true, 30), (57, true, 10), (58, true, 10), (59, true, 30), (60, true, 40), (62, true, 28), (63, true, 14), (65, true, 14), (67, true, 28), (69, true, 28), (71, true, 30), (73, true, 50), (74, true, 30), (76, true, 28), (77, true, 60), (78, true, 50), (79, true, 10), (80, true, 10), (81, true, 30), (82, true, 70), (83, true, 10), (85, true, 28), (86, true, 28), (88, true, 14), (89, true, 14), (91, true, 28), (94, true, 28), (95, true, 5), (96, true, 28), (97, true, 2), (98, true, 70), (100, true, 70), (101, true, 70), (102, true, 70), (104, true, 42), (107, true, 70), (108, true, 70), (109, true, 70), (112, true, 70), (113, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse21_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse21)
    (cert := [(3, true, 7), (4, true, 20), (5, true, 20), (7, true, 20), (8, true, 13), (9, true, 20), (10, true, 20), (11, true, 20), (13, true, 7), (17, true, 7), (19, true, 10), (20, true, 10), (21, true, 10), (23, true, 7), (25, true, 7), (26, true, 6), (27, true, 1), (31, true, 5), (32, true, 2), (33, true, 13), (34, true, 20), (35, true, 20), (37, true, 20), (39, true, 20), (40, true, 20), (41, true, 20), (42, true, 7), (44, true, 10), (45, true, 10), (47, true, 10), (49, true, 7), (51, true, 7), (52, true, 7), (55, true, 7), (57, true, 10), (59, true, 10), (60, true, 10), (61, true, 6), (62, true, 1), (64, true, 7), (66, true, 7), (68, true, 6), (70, true, 1), (71, true, 7), (72, true, 13), (73, true, 10), (75, true, 7), (77, true, 20), (78, true, 10), (81, true, 10), (82, true, 20), (84, true, 7), (87, true, 7), (90, true, 7), (91, true, 6), (92, true, 1), (93, true, 3), (94, true, 4), (96, true, 7), (97, true, 3), (98, true, 20), (99, true, 20), (100, true, 20), (101, true, 20), (102, true, 20), (104, true, 13), (107, true, 20), (108, true, 20), (109, true, 20), (111, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse21_subset r hr


end ProofLab.Erdos1011N41
