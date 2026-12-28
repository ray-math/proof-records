import ProofLab.Erdos1011N41S10A5L5R127J101T6Sparse20

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse20)
    (cert := [(2, true, 6), (4, true, 6), (5, true, 6), (7, true, 4), (8, true, 2), (9, true, 6), (12, true, 6), (13, true, 4), (14, true, 2), (16, true, 6), (19, true, 6), (20, true, 1), (21, true, 4), (22, true, 5), (25, true, 5), (27, true, 6), (30, true, 6), (31, true, 6), (34, true, 6), (35, true, 6), (36, true, 6), (37, true, 6), (39, true, 24), (40, true, 56), (42, true, 6), (43, true, 5), (44, true, 1), (45, true, 4), (47, true, 5), (48, true, 18), (50, true, 6), (52, true, 6), (55, true, 6), (57, true, 6), (58, true, 2), (59, true, 3), (60, true, 5), (62, true, 1), (63, true, 1), (64, true, 3), (65, true, 6), (69, true, 6), (71, true, 6), (74, true, 6), (77, true, 6), (78, true, 5), (80, true, 6), (82, true, 1), (84, true, 10), (86, true, 4), (87, true, 6), (88, true, 5), (91, true, 4), (92, true, 6), (94, true, 6), (97, true, 6), (99, true, 6), (101, true, 6), (102, true, 2), (105, true, 1), (107, true, 6), (108, true, 6), (109, true, 2), (110, true, 6), (111, true, 6), (113, true, 6), (115, false, 18), (116, true, 6), (117, true, 24), (118, true, 6), (121, false, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse20_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t6_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 6 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t6_sparse20)
    (cert := [(0, true, 180), (1, true, 180), (3, true, 180), (6, true, 180), (9, true, 180), (10, true, 63), (11, true, 117), (12, true, 180), (13, true, 180), (15, true, 45), (17, true, 18), (18, true, 63), (21, true, 180), (22, true, 117), (23, true, 63), (24, true, 20), (25, true, 20), (26, true, 140), (28, true, 63), (29, true, 63), (32, true, 63), (33, true, 54), (34, true, 9), (35, true, 180), (37, true, 180), (38, true, 720), (39, true, 180), (41, true, 117), (42, true, 63), (43, true, 180), (45, true, 180), (46, true, 180), (49, true, 63), (51, true, 63), (53, true, 9), (54, true, 54), (56, true, 63), (58, true, 20), (59, true, 160), (61, true, 180), (62, true, 180), (66, true, 63), (67, true, 18), (68, true, 45), (70, true, 63), (72, true, 54), (73, true, 9), (75, true, 20), (76, true, 200), (77, true, 60), (78, true, 40), (79, true, 40), (81, true, 63), (83, true, 360), (85, true, 180), (88, true, 200), (89, true, 160), (90, true, 20), (91, true, 200), (92, true, 63), (93, true, 63), (95, true, 36), (96, true, 27), (98, true, 63), (100, true, 63), (103, true, 63), (104, true, 27), (106, true, 180), (109, true, 180), (110, true, 180), (111, true, 180), (113, true, 180), (116, true, 180), (117, true, 180), (121, true, 117), (122, false, 720)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t6_sparse20_subset r hr


end ProofLab.Erdos1011N41
