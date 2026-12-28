import ProofLab.Erdos1011N41S10A5L7R503J405T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J405t3_sparse1)
    (cert := [(1, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (7, true, 14), (10, true, 14), (11, true, 14), (12, true, 14), (13, true, 42), (14, true, 14), (15, true, 14), (17, true, 12), (18, true, 12), (19, true, 10), (20, true, 12), (21, true, 8), (22, true, 2), (34, true, 14), (40, true, 14), (41, true, 12), (42, true, 14), (44, true, 4), (45, true, 14), (46, true, 8), (47, true, 12), (49, true, 10), (52, true, 4), (53, true, 18), (54, true, 4), (57, true, 12), (58, true, 10), (59, true, 26), (60, true, 12), (61, true, 6), (62, true, 4), (65, true, 26), (67, true, 28), (75, true, 14), (95, true, 14), (110, true, 14), (114, true, 14), (117, true, 14), (119, true, 14), (129, true, 5), (130, true, 2), (132, true, 14), (136, true, 14), (138, true, 14), (141, false, 24), (142, true, 14), (143, true, 14), (144, false, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R503J405t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J405t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 405 3 ++ [⟨[(686, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J405t3_sparse1)
    (cert := [(0, true, 1836), (2, true, 71), (6, true, 284), (8, true, 71), (9, true, 142), (10, true, 1765), (12, true, 422), (13, true, 777), (14, true, 635), (15, true, 564), (16, true, 1059), (17, true, 353), (18, true, 353), (20, true, 353), (23, true, 71), (24, true, 71), (25, true, 71), (26, true, 71), (27, true, 71), (28, true, 71), (29, true, 71), (30, true, 71), (31, true, 71), (32, true, 71), (33, true, 71), (34, true, 706), (35, true, 71), (36, true, 71), (37, true, 63), (38, true, 8), (39, true, 71), (40, true, 1765), (41, true, 353), (42, true, 1765), (43, true, 71), (44, true, 452), (45, true, 381), (46, true, 226), (47, true, 353), (48, true, 71), (50, true, 71), (51, true, 71), (52, true, 424), (53, true, 282), (54, true, 353), (55, true, 4), (56, true, 67), (59, true, 706), (60, true, 353), (63, true, 381), (64, true, 226), (65, true, 452), (66, true, 28), (68, true, 1836), (69, true, 71), (70, true, 71), (71, true, 71), (72, true, 71), (73, true, 67), (74, true, 4), (76, true, 706), (77, true, 71), (78, true, 71), (79, true, 71), (80, true, 71), (81, true, 71), (82, true, 71), (83, true, 71), (84, true, 71), (85, true, 71), (86, true, 71), (87, true, 24), (88, true, 47), (89, true, 71), (90, true, 71), (91, true, 71), (92, true, 71), (93, true, 71), (94, true, 71), (96, true, 706), (97, true, 71), (98, true, 71), (99, true, 71), (100, true, 71), (101, true, 71), (102, true, 71), (103, true, 71), (104, true, 71), (105, true, 71), (106, true, 71), (107, true, 71), (108, true, 71), (109, true, 71), (110, true, 353), (111, true, 353), (112, true, 71), (113, true, 418), (114, true, 359), (115, true, 67), (116, true, 4), (117, true, 706), (118, true, 71), (120, true, 706), (121, true, 71), (122, true, 71), (123, true, 71), (124, true, 71), (125, true, 8), (126, true, 63), (127, true, 71), (128, true, 71), (130, true, 353), (131, true, 1765), (132, true, 1836), (133, true, 1836), (134, true, 1836), (135, true, 1836), (136, true, 1765), (137, true, 1059), (138, true, 1836), (139, true, 706), (140, true, 71), (141, false, 734), (142, true, 1765), (143, true, 1765), (144, true, 1836)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R503J405t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
