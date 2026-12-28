import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse144

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf288 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse144)
    (cert := [(1, true, 20), (3, true, 20), (5, true, 20), (6, true, 20), (8, true, 20), (11, true, 20), (12, true, 20), (13, true, 20), (17, true, 20), (19, true, 1), (20, true, 6), (21, true, 4), (22, true, 3), (23, true, 20), (24, true, 20), (25, true, 20), (26, true, 20), (27, true, 20), (28, true, 20), (30, true, 1), (31, true, 6), (33, true, 7), (35, true, 5), (36, true, 2), (38, true, 7), (39, true, 20), (41, true, 7), (42, true, 20), (43, true, 20), (45, true, 20), (46, true, 7), (47, true, 420), (51, true, 40), (53, true, 40), (56, true, 40), (57, true, 7), (60, true, 7), (62, true, 7), (64, true, 7), (65, true, 20), (66, true, 20), (67, true, 20), (68, true, 20), (69, true, 40), (70, true, 7), (73, true, 7), (74, true, 4), (75, true, 3), (76, true, 7), (80, true, 80), (81, true, 6), (82, true, 1), (85, true, 80), (87, true, 40), (89, true, 80), (90, true, 20), (92, true, 20), (94, true, 7), (96, true, 7), (97, true, 7), (98, true, 7), (100, true, 7), (102, true, 7), (103, true, 13), (104, true, 20), (105, true, 20), (107, true, 20), (108, true, 20), (109, true, 20), (111, false, 7), (112, false, 20), (115, true, 20), (116, true, 20), (118, false, 420)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse144_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf289 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse144)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 16), (4, true, 2), (5, true, 20), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 22), (12, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (18, true, 2), (21, true, 2), (24, true, 2), (25, true, 2), (28, true, 2), (29, true, 2), (32, true, 2), (34, true, 2), (37, true, 2), (39, true, 32), (40, true, 20), (41, true, 40), (42, true, 8), (43, true, 4), (44, true, 2), (45, true, 2), (46, true, 2), (48, true, 50), (49, true, 30), (50, true, 2), (52, true, 2), (54, true, 18), (55, true, 2), (58, true, 2), (59, true, 2), (61, true, 2), (63, true, 2), (66, true, 2), (67, true, 2), (69, true, 2), (71, true, 2), (72, true, 2), (74, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (83, true, 2), (84, true, 4), (86, true, 2), (88, true, 4), (91, true, 2), (93, true, 2), (95, true, 2), (97, true, 2), (99, true, 2), (100, true, 2), (101, true, 1), (104, true, 2), (105, true, 2), (106, true, 2), (107, true, 2), (108, true, 2), (109, true, 32), (110, true, 20), (111, false, 40), (112, false, 8), (113, false, 18), (114, false, 2), (115, true, 4), (116, true, 2), (117, false, 30), (118, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse144_subset r hr


end ProofLab.Erdos1011N41
