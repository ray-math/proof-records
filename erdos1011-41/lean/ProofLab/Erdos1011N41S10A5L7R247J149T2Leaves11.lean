import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse11

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t2_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t2_sparse11)
    (cert := [(9, true, 1), (50, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 1), (138, true, 1), (150, false, 1), (151, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t2_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t2_sparse11)
    (cert := [(0, true, 128), (1, true, 58), (2, true, 122), (3, true, 494), (4, true, 250), (5, true, 70), (6, true, 6), (7, true, 116), (8, true, 122), (9, true, 122), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 122), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 6), (20, true, 61), (21, true, 6), (22, true, 122), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 61), (27, true, 6), (28, true, 61), (29, true, 6), (30, true, 6), (31, true, 122), (32, true, 122), (33, true, 6), (34, true, 122), (35, true, 4), (36, true, 2), (37, true, 122), (38, true, 244), (39, true, 6), (40, true, 6), (41, true, 6), (42, true, 6), (43, true, 6), (44, true, 6), (45, true, 6), (46, true, 6), (47, true, 6), (48, true, 488), (49, true, 6), (51, true, 122), (52, true, 610), (53, true, 616), (54, true, 610), (55, true, 6), (60, true, 1342), (61, true, 1476), (62, true, 61), (63, true, 24), (64, true, 6), (65, true, 122), (66, true, 6), (67, true, 6), (68, true, 61), (69, true, 6), (70, true, 500), (71, true, 372), (72, true, 61), (73, true, 6), (74, true, 122), (75, true, 122), (76, true, 122), (77, true, 6), (78, true, 122), (79, true, 6), (80, true, 122), (81, true, 244), (82, true, 6), (83, true, 6), (84, true, 6), (85, true, 6), (86, true, 4), (87, true, 2), (88, true, 6), (89, true, 6), (90, true, 6), (91, true, 6), (92, true, 6), (93, true, 6), (94, true, 61), (95, true, 122), (96, true, 122), (97, true, 61), (98, true, 122), (99, true, 122), (100, true, 6), (101, true, 122), (102, true, 244), (103, true, 61), (104, true, 6), (105, true, 6), (106, true, 6), (107, true, 6), (108, true, 12), (109, true, 122), (110, true, 43), (111, true, 6), (112, true, 61), (113, true, 128), (114, true, 55), (115, true, 6), (116, true, 122), (117, true, 6), (118, true, 122), (119, true, 244), (120, true, 122), (121, true, 244), (122, true, 6), (123, true, 98), (124, true, 24), (125, true, 244), (126, true, 6), (127, true, 244), (128, true, 6), (129, true, 6), (130, true, 6), (131, true, 6), (132, true, 6), (133, true, 6), (134, true, 61), (135, true, 128), (136, true, 128), (137, true, 616), (138, true, 128), (139, true, 122), (140, true, 6), (141, false, 6), (142, false, 372), (143, true, 500), (144, false, 1342), (145, false, 6), (146, false, 1476), (147, true, 122), (148, false, 488), (149, true, 24), (150, true, 1958)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse11_subset r hr


end ProofLab.Erdos1011N41
