import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse341

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf682 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(1348, (1 : Int))], some (1 : Int), none⟩, ⟨[(1321, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(1348, (1 : Int))], some (1 : Int), none⟩, ⟨[(1321, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse341)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 70), (3, true, 70), (4, true, 60), (6, true, 70), (7, true, 60), (8, true, 70), (9, true, 70), (10, true, 70), (11, true, 70), (13, true, 70), (14, true, 70), (15, true, 70), (16, true, 14), (19, true, 56), (21, true, 56), (22, true, 40), (24, true, 40), (26, true, 40), (29, true, 56), (31, true, 56), (33, true, 14), (34, true, 28), (35, true, 14), (37, true, 14), (38, true, 42), (39, true, 70), (40, true, 630), (42, true, 140), (44, true, 56), (47, true, 40), (48, true, 40), (50, true, 40), (51, true, 56), (52, true, 56), (54, true, 42), (55, true, 14), (56, true, 56), (59, true, 40), (60, true, 10), (62, true, 30), (63, true, 40), (65, true, 56), (66, true, 56), (68, true, 56), (69, true, 56), (71, true, 20), (72, true, 70), (75, true, 20), (77, true, 56), (78, true, 30), (79, true, 20), (80, true, 60), (84, true, 10), (86, true, 30), (87, true, 30), (88, true, 30), (89, true, 10), (90, true, 10), (91, true, 10), (93, true, 56), (94, true, 56), (95, true, 56), (96, true, 56), (98, true, 56), (100, true, 5), (101, true, 21), (102, true, 9), (104, true, 70), (105, true, 70), (106, true, 70), (107, true, 70), (108, true, 210), (109, true, 14), (111, true, 70), (114, false, 630), (115, false, 140), (116, false, 14), (117, false, 210)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse341_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf683 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(1348, (1 : Int))], some (1 : Int), none⟩, ⟨[(1321, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(1348, (1 : Int))], some (1 : Int), none⟩, ⟨[(1321, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse341)
    (cert := [(3, true, 3), (4, true, 3), (5, true, 3), (8, true, 3), (10, true, 3), (11, true, 3), (12, true, 3), (16, true, 3), (17, true, 3), (18, true, 6), (20, true, 3), (21, true, 3), (22, true, 5), (23, true, 1), (24, true, 4), (25, true, 2), (26, true, 3), (27, true, 3), (28, true, 3), (29, true, 3), (30, true, 6), (32, true, 6), (36, true, 3), (38, true, 3), (39, true, 21), (40, true, 27), (41, true, 24), (42, true, 27), (43, true, 27), (45, true, 6), (46, true, 18), (47, true, 6), (48, true, 5), (49, true, 1), (50, true, 6), (51, true, 6), (53, true, 6), (55, true, 6), (56, true, 6), (57, true, 4), (58, true, 2), (60, true, 1), (61, true, 5), (64, true, 6), (65, true, 6), (67, true, 6), (68, true, 6), (70, true, 6), (73, true, 3), (74, true, 3), (75, true, 1), (76, true, 5), (77, true, 6), (81, true, 12), (82, true, 2), (83, true, 5), (85, true, 3), (88, true, 12), (91, true, 3), (92, true, 3), (93, true, 6), (94, true, 6), (95, true, 6), (97, true, 6), (98, true, 6), (99, true, 3), (103, true, 3), (105, true, 3), (106, true, 3), (107, true, 3), (109, true, 6), (111, true, 21), (114, false, 27), (115, false, 27), (116, false, 6), (118, false, 27), (120, false, 18), (121, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse341_subset r hr


end ProofLab.Erdos1011N41
