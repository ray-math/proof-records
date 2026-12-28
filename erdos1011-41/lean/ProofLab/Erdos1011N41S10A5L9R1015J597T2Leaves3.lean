import ProofLab.Erdos1011N41S10A5L9R1015J597T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R1015J597t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 1015 597 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 1015 597 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R1015J597t2_sparse3)
    (cert := [(0, true, 9), (1, true, 10), (2, true, 7), (3, true, 13), (5, true, 6), (6, true, 22), (8, true, 14), (9, true, 22), (10, true, 1), (11, true, 14), (12, true, 14), (13, true, 14), (14, true, 1), (15, true, 7), (16, true, 7), (17, true, 14), (19, true, 1), (20, true, 14), (22, true, 14), (23, true, 1), (27, true, 7), (28, true, 7), (29, true, 1), (33, true, 14), (34, true, 14), (35, true, 8), (36, true, 5), (37, true, 1), (38, true, 6), (39, true, 1), (40, true, 8), (41, true, 14), (43, true, 4), (44, true, 10), (47, true, 7), (48, true, 7), (49, true, 7), (51, true, 7), (52, true, 38), (56, true, 14), (58, true, 1), (61, true, 1), (62, true, 1), (63, true, 1), (70, true, 14), (71, true, 14), (72, true, 1), (73, true, 1), (74, true, 1), (76, true, 1), (78, true, 1), (80, true, 1), (83, true, 1), (84, true, 1), (85, true, 1), (86, true, 7), (89, true, 3), (90, true, 4), (91, true, 7), (94, true, 7), (97, true, 8), (98, true, 8), (100, true, 6), (101, true, 2), (102, true, 8), (103, true, 8), (108, true, 7), (111, true, 7), (114, true, 7), (118, true, 1), (119, true, 6), (121, true, 7), (122, true, 22), (123, true, 22), (124, true, 22), (125, true, 8), (126, true, 22), (127, true, 22), (128, true, 22), (129, true, 8), (130, true, 7), (132, true, 1), (133, true, 14), (134, true, 14), (135, false, 38), (136, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R1015J597t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R1015J597t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 1015 597 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 1015 597 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R1015J597t2_sparse3)
    (cert := [(0, true, 56), (2, true, 8), (3, true, 76), (4, true, 64), (5, true, 56), (6, true, 38), (7, true, 6), (8, true, 94), (9, true, 132), (10, true, 32), (11, true, 94), (12, true, 94), (13, true, 94), (15, true, 56), (16, true, 38), (17, true, 94), (18, true, 6), (20, true, 62), (21, true, 32), (22, true, 94), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 6), (28, true, 94), (30, true, 6), (31, true, 38), (32, true, 56), (34, true, 94), (36, true, 94), (39, true, 32), (40, true, 32), (41, true, 94), (42, true, 38), (43, true, 38), (44, true, 6), (45, true, 6), (46, true, 6), (47, true, 32), (48, true, 32), (49, true, 14), (50, true, 18), (51, true, 32), (53, true, 94), (54, true, 6), (55, true, 6), (57, true, 6), (59, true, 6), (60, true, 6), (62, true, 6), (64, true, 6), (65, true, 6), (66, true, 6), (67, true, 6), (68, true, 6), (69, true, 94), (71, true, 100), (75, true, 6), (77, true, 6), (79, true, 6), (81, true, 6), (82, true, 6), (84, true, 6), (87, true, 32), (88, true, 6), (89, true, 32), (92, true, 32), (93, true, 6), (94, true, 38), (95, true, 6), (96, true, 32), (99, true, 32), (100, true, 38), (102, true, 32), (104, true, 2), (105, true, 30), (106, true, 6), (107, true, 36), (109, true, 2), (110, true, 6), (112, true, 28), (113, true, 10), (115, true, 38), (116, true, 6), (117, true, 32), (119, true, 6), (120, true, 6), (121, true, 47), (122, true, 68), (123, true, 132), (124, true, 126), (125, true, 126), (126, true, 126), (127, true, 126), (128, true, 126), (129, true, 38), (130, true, 32), (131, true, 6), (133, true, 94), (134, true, 100), (135, true, 94)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R1015J597t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
