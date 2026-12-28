import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse63

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf126 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse63)
    (cert := [(0, true, 60), (3, true, 60), (4, true, 60), (5, true, 60), (6, true, 60), (7, true, 60), (9, true, 60), (10, true, 60), (11, true, 60), (12, true, 50), (13, true, 16), (14, true, 16), (15, true, 60), (16, true, 30), (17, true, 20), (18, true, 60), (19, true, 50), (20, true, 60), (21, true, 10), (22, true, 40), (23, true, 4), (24, true, 12), (25, true, 16), (26, true, 16), (27, true, 16), (33, true, 60), (35, true, 60), (36, true, 16), (37, true, 16), (38, true, 1350), (41, true, 110), (43, true, 110), (46, true, 110), (48, true, 16), (50, true, 16), (52, true, 12), (53, true, 4), (54, true, 16), (56, true, 30), (57, true, 60), (58, true, 20), (59, true, 10), (60, true, 60), (61, true, 40), (62, true, 50), (63, true, 60), (65, true, 16), (68, true, 16), (69, true, 8), (70, true, 8), (72, true, 16), (75, true, 220), (76, true, 16), (79, true, 220), (82, true, 110), (85, true, 220), (87, true, 110), (88, true, 16), (91, true, 16), (92, true, 16), (95, true, 16), (96, true, 4), (97, true, 12), (100, true, 16), (101, true, 39), (102, true, 60), (103, true, 60), (104, true, 60), (105, true, 60), (106, true, 60), (110, true, 120), (111, false, 16), (115, false, 1350)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse63_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf127 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse63)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 13), (3, true, 2), (5, true, 11), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (18, true, 2), (22, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (28, true, 2), (29, true, 19), (30, true, 8), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 11), (35, true, 2), (36, true, 10), (37, true, 2), (39, true, 11), (40, true, 2), (42, true, 2), (44, true, 9), (45, true, 2), (47, true, 2), (49, true, 2), (51, true, 2), (55, true, 2), (56, true, 2), (59, true, 2), (64, true, 2), (66, true, 2), (67, true, 2), (71, true, 2), (73, true, 2), (74, true, 4), (77, true, 2), (78, true, 4), (80, true, 1), (81, true, 1), (83, true, 2), (84, true, 2), (86, true, 2), (89, true, 2), (90, true, 2), (93, true, 2), (94, true, 2), (98, true, 2), (99, true, 1), (102, true, 2), (103, true, 2), (104, true, 2), (105, true, 2), (106, true, 2), (107, false, 19), (108, false, 8), (110, true, 15), (111, false, 10), (112, false, 2), (113, true, 2), (114, false, 9), (115, true, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse63_subset r hr


end ProofLab.Erdos1011N41
