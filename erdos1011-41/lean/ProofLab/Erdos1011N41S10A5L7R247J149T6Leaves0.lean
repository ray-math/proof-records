import ProofLab.Erdos1011N41S10A5L7R247J149T6Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t6_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 6 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 6 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t6_sparse0)
    (cert := [(0, true, 8), (2, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (13, true, 8), (14, true, 8), (15, true, 20), (27, true, 1), (33, true, 1), (35, true, 1), (40, true, 8), (41, true, 4), (42, true, 8), (43, true, 8), (55, true, 116), (57, true, 1), (62, true, 1), (64, true, 1), (69, true, 28), (84, true, 1), (86, true, 8), (87, true, 6), (88, true, 7), (89, true, 8), (93, true, 28), (95, true, 1), (99, true, 8), (100, true, 8), (101, true, 6), (102, true, 7), (105, true, 1), (106, true, 7), (107, true, 7), (108, true, 7), (109, true, 8), (112, true, 28), (115, true, 8), (116, true, 12), (117, true, 8), (120, true, 28), (123, true, 4), (124, true, 8), (125, true, 8), (126, true, 8), (133, true, 1), (134, true, 13), (136, true, 8), (138, true, 8), (139, true, 8), (145, false, 116)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t6_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 6 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 6 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t6_sparse0)
    (cert := [(0, true, 431), (1, true, 109), (3, true, 342), (5, true, 98), (6, true, 282), (8, true, 224), (9, true, 69), (10, true, 431), (11, true, 126), (12, true, 408), (13, true, 408), (14, true, 339), (15, true, 68), (16, true, 23), (17, true, 23), (18, true, 5), (19, true, 18), (20, true, 23), (21, true, 23), (22, true, 23), (23, true, 23), (24, true, 23), (25, true, 23), (26, true, 66), (27, true, 172), (28, true, 23), (29, true, 23), (30, true, 23), (31, true, 23), (32, true, 68), (33, true, 170), (34, true, 23), (35, true, 238), (36, true, 23), (37, true, 23), (38, true, 23), (39, true, 23), (41, true, 68), (42, true, 408), (44, true, 23), (45, true, 23), (46, true, 23), (47, true, 23), (48, true, 23), (49, true, 23), (50, true, 23), (51, true, 23), (52, true, 23), (53, true, 23), (54, true, 23), (56, true, 408), (57, true, 238), (58, true, 23), (59, true, 23), (60, true, 23), (61, true, 23), (62, true, 238), (63, true, 23), (64, true, 238), (65, true, 23), (66, true, 23), (67, true, 23), (68, true, 23), (70, true, 408), (71, true, 68), (72, true, 23), (73, true, 23), (74, true, 23), (75, true, 23), (76, true, 23), (77, true, 23), (78, true, 23), (79, true, 23), (80, true, 23), (81, true, 11), (82, true, 12), (83, true, 23), (84, true, 236), (85, true, 2), (88, true, 168), (89, true, 363), (90, true, 183), (91, true, 23), (92, true, 136), (94, true, 340), (95, true, 238), (96, true, 23), (97, true, 23), (98, true, 23), (100, true, 431), (102, true, 170), (103, true, 113), (104, true, 23), (105, true, 238), (106, true, 193), (107, true, 193), (108, true, 193), (109, true, 135), (110, true, 23), (111, true, 23), (113, true, 272), (114, true, 204), (115, true, 339), (117, true, 137), (118, true, 23), (119, true, 272), (121, true, 204), (122, true, 23), (123, true, 68), (126, true, 408), (127, true, 23), (128, true, 23), (129, true, 23), (130, true, 23), (131, true, 23), (132, true, 23), (133, true, 238), (135, true, 431), (136, true, 431), (137, true, 431), (138, true, 431), (139, true, 408), (140, true, 23), (145, true, 408)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
