import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse102

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf204 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse102)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (13, true, 126), (19, true, 126), (20, true, 198), (22, true, 198), (23, true, 198), (27, true, 18), (28, true, 108), (32, true, 126), (34, true, 126), (35, true, 126), (37, true, 198), (38, true, 198), (39, true, 198), (45, true, 126), (46, true, 198), (48, true, 198), (49, true, 198), (53, true, 126), (58, true, 54), (59, true, 72), (61, true, 72), (63, true, 54), (64, true, 36), (66, true, 90), (68, true, 66), (69, true, 132), (71, true, 110), (72, true, 88), (73, true, 198), (76, true, 54), (78, true, 72), (81, true, 126), (83, true, 126), (84, true, 126), (86, true, 220), (87, true, 154), (88, true, 22), (91, true, 36), (92, true, 90), (93, true, 22), (94, true, 110), (95, true, 22), (96, true, 22), (97, true, 220), (98, true, 22), (99, true, 220), (101, true, 198), (103, true, 198), (104, true, 198), (106, true, 126), (109, true, 126), (112, true, 126), (113, true, 126), (114, true, 126), (116, true, 27), (117, true, 72), (118, true, 198), (119, true, 198), (120, true, 198), (121, true, 198), (122, false, 1062), (123, true, 198), (124, true, 198), (127, false, 396), (128, true, 198), (129, true, 198), (130, true, 198)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse102_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf205 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩, ⟨[(1300, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse102)
    (cert := [(0, true, 54), (1, true, 57), (2, true, 57), (3, true, 57), (4, true, 57), (5, true, 57), (6, true, 57), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 3), (11, true, 3), (12, true, 48), (13, true, 54), (14, true, 15), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 117), (20, true, 114), (21, true, 3), (22, true, 114), (24, true, 114), (25, true, 3), (26, true, 3), (27, true, 57), (28, true, 48), (29, true, 12), (30, true, 3), (31, true, 3), (32, true, 117), (33, true, 3), (34, true, 117), (35, true, 117), (36, true, 789), (40, true, 3), (41, true, 3), (42, true, 3), (43, true, 3), (44, true, 117), (46, true, 114), (47, true, 3), (48, true, 114), (49, true, 57), (50, true, 57), (51, true, 3), (52, true, 3), (54, true, 117), (55, true, 3), (56, true, 3), (57, true, 117), (60, true, 3), (62, true, 117), (65, true, 27), (66, true, 39), (67, true, 51), (69, true, 114), (70, true, 3), (71, true, 95), (72, true, 19), (73, true, 114), (74, true, 3), (75, true, 3), (77, true, 117), (79, true, 3), (80, true, 3), (81, true, 117), (82, true, 3), (83, true, 117), (84, true, 117), (85, true, 3), (86, true, 76), (87, true, 133), (88, true, 19), (89, true, 3), (90, true, 117), (93, true, 19), (94, true, 38), (95, true, 19), (96, true, 19), (97, true, 133), (98, true, 76), (99, true, 133), (100, true, 57), (102, true, 228), (104, true, 114), (105, true, 3), (107, true, 117), (108, true, 51), (109, true, 36), (110, true, 30), (111, true, 3), (112, true, 117), (113, true, 117), (114, true, 117), (115, true, 3), (116, true, 54), (118, true, 57), (119, true, 57), (120, true, 57), (121, true, 57), (122, false, 1143), (123, true, 57), (124, true, 57), (125, false, 57), (128, false, 399), (130, false, 789)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse102_subset r hr


end ProofLab.Erdos1011N41
