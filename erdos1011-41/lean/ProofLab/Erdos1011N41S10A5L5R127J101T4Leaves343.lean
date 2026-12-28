import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse343

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf686 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(1348, (1 : Int))], some (1 : Int), none⟩, ⟨[(1321, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(1348, (1 : Int))], some (1 : Int), none⟩, ⟨[(1321, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse343)
    (cert := [(0, true, 6), (2, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 5), (18, true, 3), (19, true, 2), (20, true, 3), (22, true, 3), (24, true, 3), (26, true, 4), (27, true, 1), (28, true, 5), (30, true, 1), (31, true, 4), (32, true, 2), (33, true, 3), (35, true, 35), (37, true, 34), (40, true, 5), (41, true, 3), (43, true, 3), (45, true, 3), (46, true, 5), (48, true, 5), (50, true, 5), (51, true, 5), (53, true, 6), (54, true, 6), (55, true, 6), (56, true, 3), (58, true, 3), (61, true, 3), (63, true, 5), (66, true, 5), (68, true, 5), (70, true, 5), (71, true, 3), (73, true, 6), (74, true, 5), (76, true, 3), (78, true, 6), (80, true, 3), (81, true, 3), (82, true, 3), (84, true, 5), (85, true, 4), (86, true, 1), (90, true, 5), (92, true, 5), (94, true, 5), (96, true, 2), (97, true, 1), (99, true, 6), (100, true, 6), (102, true, 6), (103, true, 6), (104, true, 12), (109, false, 35), (111, false, 12), (113, false, 34), (114, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse343_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf687 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(1348, (1 : Int))], some (1 : Int), none⟩, ⟨[(1321, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(1348, (1 : Int))], some (1 : Int), none⟩, ⟨[(1321, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse343)
    (cert := [(1, true, 14), (2, true, 14), (3, true, 14), (4, true, 12), (5, true, 14), (7, true, 14), (9, true, 2), (10, true, 14), (11, true, 14), (12, true, 14), (13, true, 14), (14, true, 14), (16, true, 12), (17, true, 10), (18, true, 2), (21, true, 8), (22, true, 8), (23, true, 6), (25, true, 2), (26, true, 2), (27, true, 10), (28, true, 4), (29, true, 8), (30, true, 12), (33, true, 12), (34, true, 14), (35, true, 62), (36, true, 106), (38, true, 14), (39, true, 12), (42, true, 8), (43, true, 2), (44, true, 6), (45, true, 8), (47, true, 12), (48, true, 12), (49, true, 12), (52, true, 12), (56, true, 4), (57, true, 4), (59, true, 8), (60, true, 6), (62, true, 2), (64, true, 12), (65, true, 12), (67, true, 12), (69, true, 12), (71, true, 12), (72, true, 10), (74, true, 12), (75, true, 4), (76, true, 14), (77, true, 4), (79, true, 2), (81, true, 8), (82, true, 14), (83, true, 2), (84, true, 12), (86, true, 12), (87, true, 2), (88, true, 4), (89, true, 6), (91, true, 12), (93, true, 12), (95, true, 1), (96, true, 4), (97, true, 2), (98, true, 14), (101, true, 14), (102, true, 14), (103, true, 14), (104, true, 28), (106, true, 14), (109, false, 62), (110, false, 106), (111, false, 28), (113, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse343_subset r hr


end ProofLab.Erdos1011N41
