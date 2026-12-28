import ProofLab.Erdos1011N41S10A5L7R247J149T6Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t6_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 6 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 6 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t6_sparse2)
    (cert := [(0, true, 431), (1, true, 230), (2, true, 408), (3, true, 230), (4, true, 201), (5, true, 69), (6, true, 431), (7, true, 178), (8, true, 342), (9, true, 408), (10, true, 339), (11, true, 68), (12, true, 23), (13, true, 23), (14, true, 23), (15, true, 23), (16, true, 6), (17, true, 17), (18, true, 23), (19, true, 23), (20, true, 23), (21, true, 23), (22, true, 238), (23, true, 23), (24, true, 23), (25, true, 23), (26, true, 23), (27, true, 148), (28, true, 90), (29, true, 23), (30, true, 45), (31, true, 193), (32, true, 23), (33, true, 23), (34, true, 23), (35, true, 23), (36, true, 68), (37, true, 408), (38, true, 23), (39, true, 23), (40, true, 23), (41, true, 23), (42, true, 23), (43, true, 23), (44, true, 23), (45, true, 23), (46, true, 17), (47, true, 6), (48, true, 23), (50, true, 23), (55, true, 408), (56, true, 238), (57, true, 23), (58, true, 23), (59, true, 23), (60, true, 23), (61, true, 238), (62, true, 23), (63, true, 90), (64, true, 148), (65, true, 23), (66, true, 23), (67, true, 23), (68, true, 23), (69, true, 68), (70, true, 408), (71, true, 23), (72, true, 23), (73, true, 23), (74, true, 23), (75, true, 23), (76, true, 23), (77, true, 23), (78, true, 23), (79, true, 23), (80, true, 23), (81, true, 23), (82, true, 238), (83, true, 408), (84, true, 170), (85, true, 136), (86, true, 23), (87, true, 204), (88, true, 272), (89, true, 45), (90, true, 193), (91, true, 23), (92, true, 23), (93, true, 23), (94, true, 66), (95, true, 205), (96, true, 318), (97, true, 125), (98, true, 23), (99, true, 238), (100, true, 431), (101, true, 283), (102, true, 23), (103, true, 23), (104, true, 204), (105, true, 272), (106, true, 264), (107, true, 212), (108, true, 11), (109, true, 12), (110, true, 340), (111, true, 136), (112, true, 23), (113, true, 68), (114, true, 408), (115, true, 23), (116, true, 23), (117, true, 23), (118, true, 23), (119, true, 23), (120, true, 23), (121, true, 238), (122, true, 431), (123, true, 431), (124, true, 431), (125, true, 431), (126, true, 408), (127, true, 23), (133, true, 408)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t6_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t6_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 6 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 6 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t6_sparse2)
    (cert := [(9, true, 1), (49, true, 1), (51, true, 1), (52, true, 1), (53, true, 1), (54, true, 1), (125, true, 1), (129, false, 1), (132, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t6_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
