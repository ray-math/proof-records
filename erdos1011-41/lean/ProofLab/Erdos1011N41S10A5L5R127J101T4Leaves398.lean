import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse398

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf796 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse398)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (3, true, 20), (6, true, 20), (7, true, 20), (8, true, 20), (10, true, 7), (14, true, 1), (15, true, 6), (16, true, 10), (17, true, 10), (18, true, 10), (21, true, 7), (23, true, 7), (27, true, 1), (28, true, 6), (29, true, 6), (30, true, 1), (32, true, 20), (34, true, 20), (38, true, 20), (39, true, 20), (40, true, 20), (42, true, 20), (43, true, 20), (44, true, 13), (46, true, 7), (47, true, 10), (48, true, 10), (51, true, 10), (52, true, 20), (53, true, 7), (55, true, 7), (58, true, 7), (60, true, 7), (62, true, 10), (65, true, 10), (66, true, 10), (68, true, 3), (70, true, 4), (71, true, 7), (74, true, 7), (75, true, 7), (77, true, 10), (78, true, 20), (80, true, 5), (81, true, 2), (83, true, 10), (84, true, 10), (85, true, 10), (92, true, 10), (93, true, 10), (95, true, 10), (98, true, 1), (99, true, 6), (102, true, 7), (103, true, 7), (106, true, 7), (109, true, 7), (111, true, 7), (112, true, 3), (115, true, 20), (116, true, 20), (117, true, 20), (118, true, 20), (120, true, 20), (122, true, 20), (123, true, 20), (124, true, 60), (125, true, 40), (126, true, 13)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse398_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf797 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse398)
    (cert := [(0, true, 126), (4, true, 126), (5, true, 126), (6, true, 126), (7, true, 126), (8, true, 126), (9, true, 36), (11, true, 36), (12, true, 126), (13, true, 126), (14, true, 36), (16, true, 162), (17, true, 162), (18, true, 72), (19, true, 90), (20, true, 108), (22, true, 54), (23, true, 18), (24, true, 54), (25, true, 90), (26, true, 126), (27, true, 36), (29, true, 72), (31, true, 90), (33, true, 1008), (35, true, 126), (36, true, 126), (37, true, 468), (41, true, 1008), (45, true, 162), (47, true, 162), (49, true, 162), (50, true, 162), (54, true, 162), (56, true, 162), (57, true, 162), (59, true, 162), (61, true, 162), (63, true, 22), (64, true, 22), (65, true, 118), (67, true, 162), (69, true, 162), (72, true, 162), (73, true, 162), (76, true, 162), (77, true, 22), (78, true, 184), (79, true, 118), (82, true, 162), (83, true, 184), (85, true, 66), (86, true, 8), (87, true, 66), (88, true, 58), (89, true, 184), (90, true, 22), (91, true, 14), (92, true, 54), (94, true, 270), (96, true, 126), (97, true, 36), (100, true, 162), (101, true, 162), (104, true, 36), (105, true, 126), (107, true, 162), (108, true, 162), (110, true, 81), (113, true, 126), (114, true, 126), (117, true, 126), (118, true, 126), (121, true, 252), (122, false, 1008), (124, false, 468), (125, false, 1008)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse398_subset r hr


end ProofLab.Erdos1011N41
