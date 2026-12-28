import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse415

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf830 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse415)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 7), (3, true, 20), (5, true, 20), (6, true, 13), (7, true, 20), (8, true, 20), (9, true, 20), (10, true, 1), (11, true, 6), (13, true, 7), (14, true, 20), (17, true, 20), (18, true, 20), (19, true, 7), (22, true, 7), (23, true, 2), (24, true, 5), (26, true, 6), (27, true, 1), (30, true, 93), (31, true, 20), (32, true, 20), (33, true, 20), (35, true, 20), (37, true, 7), (39, true, 20), (40, true, 20), (42, true, 20), (44, true, 7), (45, true, 7), (47, true, 7), (49, true, 7), (51, true, 20), (54, true, 20), (55, true, 20), (56, true, 7), (57, true, 7), (59, true, 7), (61, true, 1), (62, true, 6), (66, true, 40), (69, true, 7), (72, true, 20), (75, true, 20), (79, true, 20), (80, true, 4), (81, true, 4), (82, true, 4), (83, true, 4), (84, true, 4), (85, true, 24), (86, true, 4), (87, true, 20), (88, true, 5), (90, true, 2), (92, true, 7), (93, true, 6), (94, true, 1), (96, true, 7), (98, true, 7), (101, true, 7), (102, true, 3), (104, true, 13), (105, true, 20), (106, true, 20), (107, true, 20), (108, true, 20), (111, true, 40), (112, true, 20), (114, true, 20), (116, false, 93)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse415_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf831 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse415)
    (cert := [(0, true, 198), (2, true, 198), (4, true, 198), (7, true, 198), (8, true, 198), (9, true, 198), (10, true, 108), (12, true, 36), (13, true, 144), (15, true, 198), (16, true, 198), (18, true, 198), (20, true, 108), (21, true, 36), (22, true, 144), (23, true, 18), (24, true, 126), (25, true, 54), (28, true, 36), (29, true, 54), (31, true, 198), (32, true, 198), (33, true, 198), (34, true, 396), (35, true, 198), (36, true, 1242), (37, true, 144), (38, true, 198), (41, true, 198), (42, true, 198), (43, true, 90), (44, true, 54), (46, true, 144), (48, true, 144), (50, true, 144), (52, true, 198), (53, true, 198), (55, true, 198), (56, true, 144), (58, true, 144), (60, true, 144), (63, true, 144), (64, true, 22), (65, true, 22), (66, true, 220), (67, true, 110), (68, true, 22), (70, true, 54), (71, true, 90), (72, true, 22), (73, true, 220), (74, true, 22), (75, true, 110), (76, true, 22), (77, true, 22), (78, true, 220), (83, true, 396), (87, true, 198), (89, true, 144), (91, true, 144), (95, true, 144), (97, true, 144), (99, true, 144), (100, true, 45), (101, true, 54), (103, true, 198), (106, true, 198), (107, true, 198), (108, true, 198), (111, true, 396), (112, true, 198), (114, true, 198), (117, false, 396), (119, false, 1242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse415_subset r hr


end ProofLab.Erdos1011N41
