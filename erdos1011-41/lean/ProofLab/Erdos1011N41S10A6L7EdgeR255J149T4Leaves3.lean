import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T4Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t4_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 4 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1382, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 4 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1382, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t4_sparse3)
    (cert := [(0, true, 7588), (1, true, 2268), (3, true, 7588), (5, true, 2366), (6, true, 2954), (8, true, 7588), (9, true, 3626), (10, true, 1512), (12, true, 7588), (14, true, 6734), (17, true, 7588), (18, true, 7588), (19, true, 7588), (20, true, 854), (21, true, 854), (22, true, 854), (23, true, 854), (24, true, 854), (25, true, 854), (26, true, 854), (27, true, 854), (28, true, 4662), (29, true, 1036), (30, true, 854), (31, true, 854), (32, true, 1036), (33, true, 854), (34, true, 854), (35, true, 854), (36, true, 854), (37, true, 1036), (38, true, 854), (39, true, 854), (40, true, 854), (41, true, 2886), (43, true, 854), (44, true, 854), (45, true, 854), (46, true, 854), (47, true, 3108), (48, true, 6734), (52, true, 6734), (53, true, 7588), (54, true, 5334), (55, true, 854), (56, true, 1036), (57, true, 1036), (58, true, 854), (59, true, 854), (60, true, 1036), (61, true, 854), (62, true, 854), (63, true, 98), (64, true, 756), (65, true, 854), (66, true, 1036), (67, true, 854), (68, true, 854), (69, true, 98), (70, true, 756), (71, true, 2886), (73, true, 98), (74, true, 756), (75, true, 854), (76, true, 854), (77, true, 854), (78, true, 854), (79, true, 2072), (80, true, 5698), (81, true, 2072), (82, true, 5698), (83, true, 854), (84, true, 2072), (85, true, 854), (87, true, 2886), (88, true, 5698), (89, true, 2072), (90, true, 854), (91, true, 2072), (92, true, 854), (93, true, 854), (94, true, 518), (95, true, 1554), (96, true, 854), (97, true, 1036), (98, true, 1218), (99, true, 6552), (100, true, 2072), (101, true, 2072), (102, true, 1036), (103, true, 854), (105, true, 2886), (107, true, 854), (108, true, 1924), (110, true, 962), (111, true, 854), (113, true, 2886), (114, true, 1924), (115, true, 962), (116, true, 6734), (118, true, 854), (119, true, 854), (120, true, 854), (121, true, 756), (122, true, 98), (123, true, 854), (124, true, 1036), (125, true, 555), (126, true, 1776), (127, true, 7588), (128, true, 6734), (129, true, 5222), (130, true, 6734), (131, true, 6734), (132, true, 854), (133, true, 3626), (134, true, 9842), (135, false, 3626), (136, true, 19656)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t4_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 4 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1382, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 4 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1382, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t4_sparse3)
    (cert := [(1, true, 1), (2, true, 1), (4, true, 1), (7, true, 1), (8, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 12), (15, true, 1), (16, true, 1), (17, true, 12), (18, true, 1), (19, true, 1), (42, true, 2), (48, true, 1), (49, true, 9), (50, true, 11), (51, true, 11), (71, true, 1), (72, true, 1), (79, true, 1), (80, true, 1), (81, true, 1), (82, true, 1), (86, true, 2), (88, true, 1), (89, true, 1), (98, true, 1), (99, true, 1), (104, true, 1), (106, true, 1), (109, true, 2), (112, true, 2), (117, true, 4), (125, true, 1), (127, true, 1), (128, true, 1), (129, true, 1), (130, true, 12), (131, true, 1), (134, true, 21), (136, false, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t4_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
