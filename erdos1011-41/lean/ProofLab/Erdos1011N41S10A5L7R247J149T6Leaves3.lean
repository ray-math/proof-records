import ProofLab.Erdos1011N41S10A5L7R247J149T6Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t6_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 6 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 6 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t6_sparse3)
    (cert := [(0, true, 24), (2, true, 24), (3, true, 24), (4, true, 24), (5, true, 24), (6, true, 24), (7, true, 24), (13, true, 24), (14, true, 24), (15, true, 60), (25, true, 1), (30, true, 1), (32, true, 1), (37, true, 24), (38, true, 24), (39, true, 12), (40, true, 24), (53, true, 348), (55, true, 1), (60, true, 1), (62, true, 1), (67, true, 84), (81, true, 1), (83, true, 22), (84, true, 23), (85, true, 24), (86, true, 16), (88, true, 84), (91, true, 1), (95, true, 24), (96, true, 7), (97, true, 23), (98, true, 24), (99, true, 7), (102, true, 1), (103, true, 24), (104, true, 16), (105, true, 23), (106, true, 22), (109, true, 84), (112, true, 24), (113, true, 36), (114, true, 24), (118, true, 84), (121, true, 24), (122, true, 12), (123, true, 24), (124, true, 24), (131, true, 1), (132, true, 41), (135, true, 24), (136, true, 24), (137, true, 24), (145, false, 348)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t6_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t6_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 6 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 6 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t6_sparse3)
    (cert := [(0, true, 431), (1, true, 178), (4, true, 408), (6, true, 52), (7, true, 213), (8, true, 201), (9, true, 69), (10, true, 431), (11, true, 195), (12, true, 342), (13, true, 408), (14, true, 339), (15, true, 68), (16, true, 23), (17, true, 23), (18, true, 23), (19, true, 23), (20, true, 23), (21, true, 23), (22, true, 23), (23, true, 23), (24, true, 23), (25, true, 238), (26, true, 23), (27, true, 23), (28, true, 23), (29, true, 23), (30, true, 238), (31, true, 23), (32, true, 238), (33, true, 23), (34, true, 23), (35, true, 23), (36, true, 23), (39, true, 340), (40, true, 136), (41, true, 23), (42, true, 23), (43, true, 23), (44, true, 23), (45, true, 23), (46, true, 23), (47, true, 23), (48, true, 23), (49, true, 23), (50, true, 11), (51, true, 12), (52, true, 23), (54, true, 408), (55, true, 238), (56, true, 23), (57, true, 23), (58, true, 23), (59, true, 23), (60, true, 238), (61, true, 23), (62, true, 238), (63, true, 23), (64, true, 23), (65, true, 23), (66, true, 23), (68, true, 68), (69, true, 408), (70, true, 23), (71, true, 23), (72, true, 23), (73, true, 23), (74, true, 23), (75, true, 23), (76, true, 23), (77, true, 23), (78, true, 23), (79, true, 23), (80, true, 23), (81, true, 170), (82, true, 68), (84, true, 102), (85, true, 431), (86, true, 181), (87, true, 23), (89, true, 408), (90, true, 68), (91, true, 238), (92, true, 23), (93, true, 23), (94, true, 23), (95, true, 66), (96, true, 58), (97, true, 170), (98, true, 408), (99, true, 12), (100, true, 23), (101, true, 45), (102, true, 193), (103, true, 431), (104, true, 135), (105, true, 148), (107, true, 23), (108, true, 23), (110, true, 272), (111, true, 204), (112, true, 247), (114, true, 229), (115, true, 17), (116, true, 6), (117, true, 408), (119, true, 68), (120, true, 23), (122, true, 68), (124, true, 408), (125, true, 23), (126, true, 23), (127, true, 23), (128, true, 23), (129, true, 23), (130, true, 23), (131, true, 238), (133, true, 431), (134, true, 431), (135, true, 431), (136, true, 431), (137, true, 408), (138, true, 23), (145, true, 408)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t6_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
