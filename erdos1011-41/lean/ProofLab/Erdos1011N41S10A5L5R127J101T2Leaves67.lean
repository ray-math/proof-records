import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse67

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf134 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse67)
    (cert := [(2, true, 2), (4, true, 2), (5, true, 2), (7, true, 6), (9, true, 2), (10, true, 2), (13, true, 2), (14, true, 2), (17, true, 2), (18, true, 2), (20, true, 2), (24, true, 2), (25, true, 2), (29, true, 2), (30, true, 2), (34, true, 2), (36, true, 2), (37, true, 14), (38, true, 6), (39, true, 2), (40, true, 10), (41, true, 2), (42, true, 2), (43, true, 4), (44, true, 2), (46, true, 10), (48, true, 2), (50, true, 2), (52, true, 2), (53, true, 4), (54, true, 2), (55, true, 4), (56, true, 8), (61, true, 2), (63, true, 2), (65, true, 2), (67, true, 2), (70, true, 2), (71, true, 2), (73, true, 4), (74, true, 2), (76, true, 2), (78, true, 2), (80, true, 2), (83, true, 2), (85, true, 2), (86, true, 2), (87, true, 2), (89, true, 4), (91, true, 2), (92, true, 4), (94, true, 2), (96, true, 2), (99, true, 2), (100, true, 2), (102, true, 2), (105, true, 2), (106, true, 1), (110, true, 2), (111, true, 2), (113, true, 2), (114, true, 2), (115, false, 14), (116, false, 6), (117, true, 2), (118, true, 2), (119, false, 4), (120, true, 12), (121, true, 10), (122, true, 12), (123, false, 4), (124, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse67_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf135 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse67)
    (cert := [(0, true, 60), (1, true, 60), (3, true, 60), (6, true, 60), (8, true, 60), (10, true, 60), (11, true, 60), (12, true, 60), (13, true, 60), (15, true, 60), (16, true, 50), (17, true, 16), (18, true, 16), (19, true, 10), (20, true, 60), (21, true, 40), (22, true, 50), (23, true, 60), (25, true, 30), (26, true, 60), (27, true, 20), (28, true, 4), (29, true, 12), (31, true, 16), (32, true, 4), (33, true, 12), (35, true, 16), (38, true, 16), (39, true, 60), (41, true, 60), (45, true, 16), (47, true, 50), (48, true, 60), (49, true, 10), (50, true, 60), (51, true, 40), (57, true, 30), (58, true, 60), (59, true, 20), (60, true, 16), (62, true, 16), (64, true, 4), (66, true, 12), (68, true, 16), (69, true, 1350), (70, true, 110), (72, true, 110), (75, true, 110), (77, true, 16), (79, true, 16), (81, true, 16), (82, true, 12), (84, true, 4), (86, true, 220), (88, true, 16), (90, true, 220), (91, true, 110), (93, true, 220), (95, true, 110), (97, true, 16), (98, true, 16), (101, true, 16), (103, true, 16), (104, true, 16), (107, true, 16), (108, true, 39), (109, true, 60), (112, true, 60), (113, true, 60), (114, true, 60), (116, false, 16), (117, true, 60), (120, true, 60), (125, false, 1350)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse67_subset r hr


end ProofLab.Erdos1011N41
