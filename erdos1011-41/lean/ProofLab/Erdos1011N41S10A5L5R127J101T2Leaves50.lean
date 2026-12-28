import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse50

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf100 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse50)
    (cert := [(0, true, 6), (1, true, 4), (3, true, 6), (5, true, 50), (6, true, 2), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 50), (12, true, 4), (14, true, 2), (15, true, 6), (17, true, 4), (19, true, 4), (23, true, 6), (24, true, 6), (28, true, 2), (29, true, 4), (30, true, 4), (31, true, 2), (32, true, 2), (34, true, 2), (35, true, 2), (36, true, 4), (38, true, 30), (39, true, 64), (40, true, 8), (41, true, 6), (42, true, 6), (45, true, 4), (47, true, 50), (48, true, 58), (49, true, 40), (50, true, 6), (52, true, 44), (53, true, 6), (55, true, 4), (57, true, 4), (59, true, 4), (61, true, 4), (65, true, 6), (66, true, 6), (69, true, 6), (72, true, 4), (73, true, 4), (76, true, 4), (79, true, 4), (80, true, 2), (81, true, 10), (83, true, 4), (84, true, 12), (86, true, 6), (88, true, 4), (89, true, 8), (91, true, 6), (93, true, 4), (95, true, 4), (97, true, 4), (101, true, 4), (102, true, 4), (103, true, 1), (104, true, 2), (106, true, 2), (107, true, 6), (108, true, 6), (109, true, 6), (110, true, 6), (111, true, 6), (112, false, 30), (113, false, 64), (114, true, 6), (117, false, 8), (118, true, 6), (119, false, 44), (121, true, 142)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse50_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf101 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse50)
    (cert := [(1, true, 60), (2, true, 60), (4, true, 60), (5, true, 60), (8, true, 60), (11, true, 60), (12, true, 60), (13, true, 60), (16, true, 50), (18, true, 18), (20, true, 12), (21, true, 6), (22, true, 60), (23, true, 50), (24, true, 60), (25, true, 10), (26, true, 40), (27, true, 60), (28, true, 30), (29, true, 20), (30, true, 18), (31, true, 12), (32, true, 6), (33, true, 6), (34, true, 12), (37, true, 18), (38, true, 18), (41, true, 60), (43, true, 60), (44, true, 60), (45, true, 18), (46, true, 1210), (49, true, 110), (51, true, 110), (54, true, 110), (56, true, 18), (58, true, 18), (60, true, 18), (62, true, 18), (63, true, 10), (64, true, 60), (65, true, 40), (66, true, 50), (67, true, 60), (68, true, 30), (69, true, 60), (70, true, 20), (71, true, 18), (74, true, 18), (75, true, 12), (77, true, 6), (78, true, 18), (81, true, 220), (82, true, 18), (85, true, 220), (87, true, 110), (90, true, 220), (91, true, 60), (92, true, 50), (94, true, 18), (96, true, 18), (98, true, 6), (99, true, 12), (100, true, 18), (102, true, 18), (104, true, 18), (105, true, 37), (107, true, 60), (108, true, 60), (109, true, 60), (110, true, 60), (111, true, 60), (112, false, 18), (114, true, 60), (120, true, 120), (121, false, 1210)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse50_subset r hr


end ProofLab.Erdos1011N41
