import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse273

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf546 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse273)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (4, true, 10), (6, true, 17), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 1), (11, true, 3), (12, true, 1), (15, true, 1), (16, true, 3), (17, true, 4), (19, true, 1), (20, true, 1), (21, true, 2), (22, true, 3), (24, true, 1), (26, true, 1), (27, true, 3), (28, true, 3), (30, true, 1), (34, true, 2), (35, true, 2), (36, true, 1), (37, true, 3), (39, true, 9), (40, true, 54), (42, true, 4), (43, true, 5), (45, true, 3), (46, true, 13), (47, true, 3), (49, true, 4), (51, true, 4), (52, true, 4), (54, true, 10), (55, true, 4), (56, true, 4), (58, true, 4), (59, true, 4), (60, true, 4), (62, true, 3), (63, true, 1), (64, true, 2), (65, true, 2), (66, true, 3), (67, true, 1), (69, true, 4), (71, true, 4), (72, true, 4), (73, true, 4), (74, true, 5), (77, true, 3), (79, true, 4), (80, true, 8), (87, true, 4), (88, true, 2), (89, true, 6), (90, true, 4), (94, true, 4), (95, true, 4), (97, true, 4), (98, true, 4), (99, true, 4), (100, true, 2), (102, true, 3), (103, true, 3), (104, true, 3), (105, true, 3), (106, true, 3), (108, false, 9), (109, false, 54), (110, false, 5), (111, false, 4), (113, true, 19), (114, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse273_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf547 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse273)
    (cert := [(3, true, 27), (5, true, 27), (7, true, 27), (8, true, 27), (9, true, 27), (10, true, 9), (12, true, 27), (13, true, 9), (14, true, 9), (15, true, 27), (18, true, 36), (19, true, 36), (22, true, 27), (23, true, 9), (25, true, 18), (27, true, 18), (29, true, 9), (31, true, 27), (32, true, 27), (33, true, 9), (37, true, 9), (38, true, 27), (39, true, 297), (40, true, 81), (41, true, 135), (43, true, 81), (44, true, 27), (45, true, 27), (48, true, 36), (50, true, 36), (53, true, 36), (55, true, 36), (56, true, 36), (57, true, 36), (59, true, 36), (61, true, 36), (62, true, 6), (63, true, 30), (64, true, 25), (65, true, 11), (67, true, 36), (68, true, 36), (70, true, 36), (72, true, 36), (73, true, 36), (74, true, 32), (75, true, 35), (76, true, 5), (78, true, 36), (80, true, 5), (81, true, 16), (82, true, 5), (83, true, 5), (84, true, 41), (85, true, 14), (86, true, 41), (87, true, 9), (88, true, 72), (91, true, 18), (92, true, 18), (93, true, 36), (96, true, 36), (97, true, 36), (98, true, 36), (99, true, 36), (100, true, 18), (101, true, 27), (102, true, 27), (104, true, 27), (105, true, 27), (106, true, 27), (108, false, 297), (109, false, 81), (110, false, 81), (112, true, 27), (113, true, 27), (115, false, 135)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse273_subset r hr


end ProofLab.Erdos1011N41
