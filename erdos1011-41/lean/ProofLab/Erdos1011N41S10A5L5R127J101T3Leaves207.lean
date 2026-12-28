import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse207

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf414 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse207)
    (cert := [(0, true, 54), (1, true, 57), (2, true, 57), (3, true, 57), (4, true, 57), (5, true, 57), (6, true, 57), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 3), (11, true, 3), (12, true, 117), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 3), (17, true, 48), (18, true, 57), (19, true, 12), (20, true, 114), (21, true, 3), (23, true, 114), (24, true, 114), (25, true, 3), (26, true, 3), (27, true, 117), (28, true, 3), (29, true, 3), (30, true, 54), (31, true, 12), (32, true, 51), (33, true, 3), (34, true, 117), (35, true, 117), (36, true, 789), (39, true, 3), (40, true, 3), (41, true, 3), (42, true, 3), (43, true, 117), (45, true, 114), (46, true, 3), (47, true, 114), (48, true, 114), (49, true, 3), (50, true, 3), (51, true, 117), (52, true, 3), (53, true, 3), (54, true, 117), (56, true, 3), (57, true, 117), (58, true, 117), (59, true, 114), (61, true, 3), (64, true, 114), (65, true, 57), (66, true, 57), (67, true, 3), (68, true, 3), (69, true, 117), (71, true, 3), (72, true, 3), (73, true, 117), (75, true, 3), (76, true, 117), (79, true, 24), (80, true, 36), (81, true, 57), (82, true, 3), (83, true, 19), (84, true, 19), (85, true, 133), (86, true, 19), (87, true, 19), (88, true, 19), (89, true, 3), (90, true, 117), (92, true, 133), (93, true, 76), (94, true, 19), (97, true, 76), (98, true, 133), (100, true, 57), (103, true, 228), (104, true, 57), (105, true, 57), (106, true, 3), (107, true, 117), (108, true, 117), (109, true, 3), (110, true, 117), (113, true, 42), (114, true, 18), (115, true, 57), (116, true, 117), (117, true, 3), (118, true, 54), (119, true, 57), (120, true, 57), (121, true, 57), (122, true, 57), (123, true, 57), (125, true, 57), (126, false, 456), (127, false, 1143), (128, false, 789)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse207_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf415 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse207)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (3, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (12, true, 6), (17, true, 3), (18, true, 3), (20, true, 6), (22, true, 6), (24, true, 6), (27, true, 6), (30, true, 3), (31, true, 3), (34, true, 6), (35, true, 6), (37, true, 3), (38, true, 39), (44, true, 6), (45, true, 6), (47, true, 6), (48, true, 6), (51, true, 6), (55, true, 6), (57, true, 6), (58, true, 6), (60, true, 6), (62, true, 1), (63, true, 1), (64, true, 4), (65, true, 3), (66, true, 3), (70, true, 6), (74, true, 6), (77, true, 3), (78, true, 3), (79, true, 6), (83, true, 1), (84, true, 7), (86, true, 4), (91, true, 6), (92, true, 7), (95, true, 2), (96, true, 3), (97, true, 4), (98, true, 7), (99, true, 1), (101, true, 1), (102, true, 1), (103, true, 12), (104, true, 3), (105, true, 3), (107, true, 6), (108, true, 6), (111, true, 3), (112, true, 3), (114, true, 6), (116, true, 6), (118, true, 3), (119, true, 3), (120, true, 3), (121, true, 3), (122, true, 3), (123, true, 3), (125, true, 3), (126, false, 24), (127, false, 57), (128, true, 3), (129, false, 39)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse207_subset r hr


end ProofLab.Erdos1011N41
