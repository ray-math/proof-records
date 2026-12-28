import ProofLab.Erdos1011N41S10A5L7R255J149T3Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1382, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1382, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t3_sparse5)
    (cert := [(0, true, 20), (2, true, 20), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 20), (11, true, 20), (12, true, 20), (13, true, 16), (14, true, 20), (15, true, 4), (18, true, 20), (19, true, 30), (41, true, 10), (42, true, 20), (43, true, 20), (56, true, 20), (60, true, 180), (73, true, 20), (81, true, 50), (95, true, 20), (96, true, 20), (97, true, 10), (98, true, 24), (99, true, 24), (100, true, 2), (105, true, 50), (106, true, 20), (107, true, 20), (108, true, 10), (117, true, 24), (118, true, 24), (119, true, 2), (120, true, 4), (125, true, 10), (127, true, 20), (128, true, 20), (133, true, 50), (137, true, 50), (147, true, 25), (152, true, 20), (155, true, 20), (158, false, 4), (160, true, 20), (162, false, 180)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t3_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1382, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], some (1 : Int), none⟩, ⟨[(940, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1382, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t3_sparse5)
    (cert := [(0, true, 264), (1, true, 24), (5, true, 264), (8, true, 48), (9, true, 264), (10, true, 39), (12, true, 24), (13, true, 264), (16, true, 24), (17, true, 240), (18, true, 168), (20, true, 24), (21, true, 24), (22, true, 24), (23, true, 24), (24, true, 24), (25, true, 33), (26, true, 33), (27, true, 24), (28, true, 24), (29, true, 33), (30, true, 24), (31, true, 24), (32, true, 24), (33, true, 24), (34, true, 33), (35, true, 24), (36, true, 24), (37, true, 24), (38, true, 24), (39, true, 24), (40, true, 24), (43, true, 200), (44, true, 24), (45, true, 24), (46, true, 24), (47, true, 24), (48, true, 24), (49, true, 24), (50, true, 24), (51, true, 24), (52, true, 24), (53, true, 24), (54, true, 24), (55, true, 24), (56, true, 240), (57, true, 33), (58, true, 33), (59, true, 24), (61, true, 240), (62, true, 24), (63, true, 33), (64, true, 24), (65, true, 240), (66, true, 207), (67, true, 207), (68, true, 24), (69, true, 24), (70, true, 24), (71, true, 33), (72, true, 177), (73, true, 240), (74, true, 231), (75, true, 24), (76, true, 24), (77, true, 24), (78, true, 24), (79, true, 24), (80, true, 24), (82, true, 200), (83, true, 24), (84, true, 24), (85, true, 24), (86, true, 24), (87, true, 24), (88, true, 24), (89, true, 24), (90, true, 24), (91, true, 24), (92, true, 24), (93, true, 24), (94, true, 24), (95, true, 207), (97, true, 66), (98, true, 132), (99, true, 141), (101, true, 24), (102, true, 66), (103, true, 24), (104, true, 200), (106, true, 117), (108, true, 156), (109, true, 24), (110, true, 66), (111, true, 24), (112, true, 24), (113, true, 42), (114, true, 24), (115, true, 24), (116, true, 33), (117, true, 231), (119, true, 42), (121, true, 24), (122, true, 9), (123, true, 24), (124, true, 24), (125, true, 80), (126, true, 40), (127, true, 80), (129, true, 24), (130, true, 24), (131, true, 24), (132, true, 160), (134, true, 40), (135, true, 24), (136, true, 40), (138, true, 160), (139, true, 24), (140, true, 24), (141, true, 24), (142, true, 24), (143, true, 24), (144, true, 24), (145, true, 24), (146, true, 33), (147, true, 47), (148, true, 40), (149, true, 264), (150, true, 264), (151, true, 264), (152, true, 264), (153, true, 240), (154, true, 24), (155, true, 240), (157, false, 66), (158, false, 66), (159, true, 654), (160, true, 648), (162, true, 240)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t3_sparse5_subset r hr


end ProofLab.Erdos1011N41
