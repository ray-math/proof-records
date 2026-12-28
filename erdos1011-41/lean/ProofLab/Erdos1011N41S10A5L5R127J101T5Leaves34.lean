import ProofLab.Erdos1011N41S10A5L5R127J101T5Sparse34

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf68 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse34)
    (cert := [(0, true, 50), (1, true, 50), (3, true, 50), (4, true, 50), (6, true, 50), (7, true, 50), (8, true, 50), (10, true, 50), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 54), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 4), (23, true, 30), (24, true, 24), (26, true, 25), (27, true, 4), (28, true, 25), (31, true, 25), (32, true, 4), (33, true, 4), (34, true, 54), (36, true, 4), (37, true, 4), (38, true, 54), (40, true, 4), (41, true, 54), (44, true, 44), (48, true, 10), (49, true, 190), (51, true, 25), (52, true, 25), (53, true, 4), (54, true, 4), (55, true, 4), (56, true, 4), (57, true, 54), (58, true, 25), (59, true, 4), (61, true, 25), (64, true, 25), (65, true, 4), (66, true, 4), (67, true, 54), (69, true, 4), (70, true, 4), (71, true, 54), (73, true, 4), (74, true, 54), (76, true, 2), (77, true, 46), (79, true, 6), (81, true, 25), (82, true, 4), (83, true, 25), (84, true, 25), (85, true, 4), (86, true, 4), (87, true, 54), (88, true, 4), (89, true, 4), (90, true, 54), (91, true, 4), (92, true, 54), (93, true, 24), (94, true, 30), (96, true, 4), (98, true, 25), (100, true, 50), (102, true, 4), (103, true, 54), (107, true, 25), (108, true, 25), (109, true, 25), (112, true, 50), (113, true, 25), (115, true, 4), (116, true, 54), (118, true, 16), (120, true, 38), (121, true, 4), (122, true, 54), (124, true, 18), (125, true, 36), (126, true, 14), (128, true, 40), (131, true, 4), (132, true, 21), (133, true, 50), (134, true, 50), (135, true, 46), (136, true, 50), (137, true, 50), (139, true, 50), (140, false, 190), (142, false, 630), (143, true, 50), (144, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse34_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf69 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse34)
    (cert := [(2, true, 198), (5, true, 198), (6, true, 198), (8, true, 198), (9, true, 198), (10, true, 198), (17, true, 18), (18, true, 162), (23, true, 162), (24, true, 18), (25, true, 198), (29, true, 198), (30, true, 198), (35, true, 180), (39, true, 180), (42, true, 18), (43, true, 162), (45, true, 36), (46, true, 36), (47, true, 108), (49, true, 1602), (50, true, 198), (52, true, 198), (57, true, 180), (58, true, 198), (60, true, 176), (62, true, 22), (63, true, 198), (68, true, 180), (72, true, 180), (75, true, 180), (77, true, 18), (78, true, 144), (79, true, 18), (80, true, 198), (83, true, 198), (84, true, 198), (87, true, 180), (90, true, 180), (92, true, 180), (95, true, 180), (97, true, 22), (98, true, 22), (99, true, 220), (100, true, 22), (101, true, 110), (104, true, 180), (105, true, 44), (106, true, 22), (107, true, 220), (109, true, 110), (110, true, 22), (111, true, 220), (112, true, 396), (114, true, 198), (117, true, 180), (119, true, 180), (123, true, 180), (125, true, 180), (126, true, 90), (127, true, 54), (128, true, 36), (129, true, 81), (130, true, 18), (133, true, 198), (134, true, 198), (136, true, 198), (137, true, 198), (139, true, 396), (140, false, 1602), (142, true, 198), (143, false, 792)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse34_subset r hr


end ProofLab.Erdos1011N41
