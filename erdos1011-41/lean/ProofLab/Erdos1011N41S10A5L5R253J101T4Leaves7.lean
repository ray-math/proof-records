import ProofLab.Erdos1011N41S10A5L5R253J101T4Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse7)
    (cert := [(0, true, 6), (3, true, 6), (6, true, 6), (8, true, 6), (9, true, 6), (10, true, 6), (14, true, 12), (30, true, 8), (31, true, 10), (32, true, 18), (44, true, 6), (45, true, 6), (46, true, 6), (48, true, 4), (49, true, 14), (60, true, 66), (62, true, 18), (64, true, 18), (76, true, 18), (78, true, 18), (90, true, 8), (91, true, 10), (92, true, 22), (93, true, 12), (94, true, 2), (95, true, 6), (96, true, 6), (97, true, 6), (98, true, 36), (106, true, 18), (112, true, 18), (117, true, 18), (118, true, 6), (119, true, 6), (120, true, 6), (121, true, 6), (122, true, 6), (124, true, 6), (126, true, 12), (127, true, 6), (128, true, 4), (129, true, 10), (130, true, 22), (133, true, 16), (134, true, 22), (135, true, 12), (136, true, 18), (139, true, 9), (143, true, 6), (144, true, 6), (146, true, 6), (147, true, 6), (149, false, 66), (150, false, 12), (151, true, 6), (152, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse7_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse7)
    (cert := [(0, true, 282), (1, true, 210), (2, true, 126), (4, true, 300), (5, true, 90), (6, true, 300), (7, true, 162), (9, true, 228), (10, true, 228), (11, true, 138), (12, true, 72), (13, true, 72), (15, true, 18), (16, true, 18), (17, true, 235), (18, true, 18), (19, true, 18), (20, true, 18), (21, true, 18), (22, true, 18), (23, true, 18), (24, true, 18), (25, true, 18), (26, true, 18), (27, true, 18), (28, true, 18), (29, true, 18), (30, true, 105), (31, true, 36), (33, true, 141), (34, true, 18), (35, true, 253), (36, true, 18), (37, true, 18), (38, true, 253), (39, true, 18), (40, true, 253), (41, true, 235), (42, true, 141), (43, true, 94), (44, true, 535), (47, true, 18), (49, true, 69), (50, true, 72), (51, true, 18), (52, true, 18), (53, true, 18), (54, true, 18), (55, true, 18), (56, true, 18), (57, true, 18), (58, true, 12), (59, true, 6), (60, true, 1066), (61, true, 18), (63, true, 141), (65, true, 141), (66, true, 18), (67, true, 253), (68, true, 18), (69, true, 18), (70, true, 253), (71, true, 18), (72, true, 253), (73, true, 188), (74, true, 47), (75, true, 235), (76, true, 535), (77, true, 18), (79, true, 141), (80, true, 18), (81, true, 18), (82, true, 18), (83, true, 18), (84, true, 18), (85, true, 12), (86, true, 6), (87, true, 18), (88, true, 18), (89, true, 253), (91, true, 141), (93, true, 264), (94, true, 159), (95, true, 141), (99, true, 282), (100, true, 141), (101, true, 253), (102, true, 235), (103, true, 141), (104, true, 94), (105, true, 535), (107, true, 18), (108, true, 253), (109, true, 235), (110, true, 235), (111, true, 535), (113, true, 18), (114, true, 47), (115, true, 188), (116, true, 535), (118, true, 517), (122, true, 47), (123, true, 188), (125, true, 282), (126, true, 141), (128, true, 18), (129, true, 87), (130, true, 159), (131, true, 159), (132, true, 18), (137, true, 18), (138, true, 18), (140, true, 94), (141, true, 47), (142, true, 282), (143, true, 282), (144, true, 300), (145, true, 65), (146, true, 300), (147, true, 282), (148, true, 18), (149, false, 1066), (151, true, 282), (152, true, 282), (153, false, 3646), (154, false, 893)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse7_subset r hr


end ProofLab.Erdos1011N41
