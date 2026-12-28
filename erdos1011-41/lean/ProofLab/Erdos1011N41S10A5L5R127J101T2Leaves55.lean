import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse55

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf110 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse55)
    (cert := [(2, true, 42), (4, true, 42), (6, true, 152), (8, true, 42), (9, true, 42), (11, true, 42), (12, true, 42), (14, true, 12), (15, true, 42), (16, true, 12), (17, true, 18), (18, true, 6), (19, true, 30), (21, true, 54), (24, true, 12), (25, true, 42), (26, true, 54), (30, true, 42), (31, true, 12), (32, true, 24), (33, true, 30), (36, true, 30), (37, true, 24), (40, true, 12), (41, true, 42), (42, true, 444), (43, true, 228), (44, true, 42), (45, true, 216), (46, true, 42), (47, true, 54), (49, true, 216), (51, true, 54), (53, true, 54), (55, true, 42), (56, true, 98), (57, true, 42), (58, true, 98), (59, true, 174), (64, true, 54), (66, true, 54), (68, true, 54), (70, true, 54), (73, true, 54), (74, true, 54), (76, true, 110), (77, true, 42), (78, true, 12), (79, true, 54), (81, true, 54), (83, true, 54), (85, true, 54), (88, true, 98), (89, true, 10), (90, true, 54), (92, true, 86), (93, true, 22), (94, true, 54), (95, true, 108), (97, true, 54), (99, true, 54), (102, true, 54), (103, true, 54), (105, true, 54), (108, true, 12), (109, true, 42), (110, true, 27), (114, true, 42), (115, true, 42), (117, true, 42), (118, true, 42), (119, false, 444), (120, false, 228), (121, true, 42), (124, true, 258), (125, true, 216), (126, true, 280), (127, false, 110), (128, false, 228)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse55_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf111 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse55)
    (cert := [(0, true, 60), (1, true, 60), (3, true, 60), (5, true, 60), (7, true, 60), (9, true, 60), (10, true, 60), (11, true, 60), (12, true, 60), (13, true, 60), (14, true, 50), (15, true, 16), (18, true, 16), (20, true, 10), (21, true, 60), (22, true, 40), (23, true, 50), (24, true, 60), (26, true, 30), (27, true, 60), (28, true, 20), (29, true, 4), (30, true, 12), (34, true, 16), (35, true, 4), (38, true, 12), (39, true, 16), (43, true, 16), (44, true, 60), (46, true, 60), (48, true, 16), (50, true, 50), (51, true, 60), (52, true, 10), (53, true, 60), (54, true, 40), (60, true, 30), (61, true, 60), (62, true, 20), (63, true, 16), (65, true, 16), (67, true, 4), (69, true, 12), (71, true, 16), (72, true, 1350), (73, true, 110), (75, true, 110), (78, true, 110), (80, true, 16), (82, true, 16), (84, true, 16), (86, true, 12), (87, true, 4), (89, true, 220), (91, true, 16), (93, true, 220), (94, true, 110), (96, true, 220), (98, true, 110), (100, true, 16), (101, true, 16), (104, true, 16), (106, true, 16), (107, true, 16), (111, true, 16), (112, true, 39), (113, true, 60), (116, true, 60), (117, true, 60), (118, true, 60), (120, false, 16), (121, true, 60), (124, true, 60), (129, false, 1350)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse55_subset r hr


end ProofLab.Erdos1011N41
