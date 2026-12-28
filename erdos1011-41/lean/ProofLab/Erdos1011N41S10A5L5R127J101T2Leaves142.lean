import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse142

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf284 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse142)
    (cert := [(3, true, 7), (4, true, 17), (5, true, 20), (6, true, 20), (7, true, 3), (8, true, 20), (9, true, 20), (10, true, 13), (11, true, 20), (14, true, 20), (19, true, 7), (20, true, 7), (22, true, 20), (23, true, 20), (25, true, 20), (27, true, 7), (29, true, 6), (32, true, 1), (33, true, 6), (35, true, 1), (36, true, 2), (38, true, 5), (39, true, 20), (40, true, 133), (45, true, 20), (46, true, 20), (48, true, 7), (49, true, 20), (52, true, 20), (54, true, 20), (56, true, 7), (57, true, 7), (59, true, 7), (62, true, 7), (64, true, 20), (67, true, 20), (69, true, 4), (70, true, 16), (71, true, 7), (73, true, 7), (75, true, 7), (77, true, 3), (79, true, 4), (81, true, 40), (83, true, 3), (84, true, 4), (87, true, 20), (88, true, 8), (89, true, 4), (90, true, 8), (92, true, 20), (93, true, 4), (94, true, 4), (95, true, 24), (97, true, 16), (99, true, 20), (101, true, 7), (104, true, 7), (105, true, 7), (108, true, 7), (109, true, 6), (110, true, 1), (113, true, 7), (114, true, 3), (115, true, 20), (116, true, 13), (117, true, 20), (118, true, 20), (119, true, 20), (120, true, 20), (121, true, 20), (122, false, 133), (123, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse142_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf285 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse142)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (6, true, 40), (11, true, 12), (12, true, 52), (13, true, 12), (14, true, 12), (15, true, 6), (16, true, 6), (17, true, 12), (18, true, 4), (20, true, 4), (21, true, 12), (22, true, 18), (23, true, 6), (24, true, 12), (25, true, 6), (26, true, 12), (27, true, 4), (28, true, 12), (30, true, 12), (31, true, 4), (33, true, 8), (34, true, 8), (36, true, 4), (37, true, 12), (39, true, 12), (41, true, 52), (42, true, 184), (43, true, 66), (44, true, 4), (47, true, 68), (48, true, 16), (50, true, 18), (51, true, 4), (52, true, 14), (53, true, 40), (54, true, 18), (55, true, 16), (58, true, 16), (60, true, 16), (61, true, 16), (63, true, 12), (65, true, 6), (66, true, 12), (68, true, 6), (69, true, 18), (72, true, 16), (74, true, 16), (76, true, 16), (78, true, 16), (80, true, 16), (82, true, 20), (85, true, 16), (86, true, 36), (91, true, 18), (96, true, 36), (98, true, 12), (100, true, 6), (102, true, 16), (103, true, 16), (106, true, 16), (107, true, 16), (111, true, 16), (112, true, 7), (113, true, 2), (117, true, 12), (118, true, 12), (119, true, 12), (120, true, 12), (121, true, 12), (122, true, 52), (123, false, 184), (124, false, 66), (125, false, 40), (127, false, 4), (128, false, 68)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse142_subset r hr


end ProofLab.Erdos1011N41
