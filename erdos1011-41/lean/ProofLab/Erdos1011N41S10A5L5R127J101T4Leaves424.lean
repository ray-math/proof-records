import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse424

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf848 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse424)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (17, true, 5), (18, true, 5), (21, true, 5), (22, true, 4), (23, true, 4), (25, true, 2), (26, true, 2), (27, true, 4), (30, true, 10), (31, true, 10), (32, true, 10), (33, true, 10), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 6), (40, true, 4), (45, true, 5), (48, true, 5), (49, true, 5), (51, true, 4), (52, true, 4), (53, true, 2), (54, true, 2), (55, true, 4), (57, true, 5), (59, true, 5), (60, true, 5), (62, true, 4), (63, true, 2), (64, true, 2), (66, true, 4), (68, true, 4), (70, true, 5), (71, true, 5), (73, true, 5), (78, true, 4), (79, true, 5), (80, true, 10), (84, true, 5), (85, true, 5), (87, true, 5), (91, true, 4), (92, true, 4), (94, true, 2), (95, true, 2), (97, true, 4), (99, true, 4), (102, true, 4), (103, true, 1), (104, true, 10), (107, true, 10), (108, true, 10), (109, true, 10), (112, true, 30), (113, true, 10), (115, true, 10), (119, true, 30), (120, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse424_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf849 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse424)
    (cert := [(0, true, 180), (3, true, 54), (4, true, 126), (5, true, 126), (6, true, 54), (7, true, 180), (10, true, 54), (11, true, 126), (12, true, 18), (13, true, 45), (15, true, 63), (16, true, 180), (19, true, 180), (20, true, 180), (22, true, 63), (24, true, 63), (26, true, 63), (28, true, 54), (29, true, 9), (30, true, 180), (31, true, 180), (32, true, 180), (34, true, 720), (40, true, 63), (41, true, 180), (42, true, 180), (43, true, 180), (44, true, 117), (46, true, 180), (47, true, 180), (50, true, 180), (51, true, 63), (52, true, 63), (54, true, 63), (55, true, 63), (56, true, 180), (58, true, 60), (59, true, 120), (61, true, 180), (62, true, 63), (63, true, 63), (65, true, 63), (67, true, 9), (69, true, 54), (70, true, 20), (71, true, 20), (72, true, 200), (73, true, 20), (74, true, 20), (75, true, 80), (76, true, 45), (77, true, 18), (79, true, 200), (80, true, 140), (81, true, 20), (82, true, 20), (83, true, 200), (86, true, 360), (88, true, 180), (89, true, 9), (90, true, 54), (92, true, 18), (93, true, 45), (94, true, 63), (96, true, 63), (98, true, 63), (100, true, 63), (101, true, 27), (104, true, 180), (105, true, 180), (106, true, 126), (107, true, 54), (108, true, 180), (109, true, 180), (112, true, 360), (113, true, 180), (114, true, 657), (115, false, 720)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse424_subset r hr


end ProofLab.Erdos1011N41
