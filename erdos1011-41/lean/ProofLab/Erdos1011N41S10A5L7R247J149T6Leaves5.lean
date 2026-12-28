import ProofLab.Erdos1011N41S10A5L7R247J149T6Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t6_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 6 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 6 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t6_sparse5)
    (cert := [(0, true, 431), (1, true, 178), (2, true, 408), (3, true, 52), (4, true, 213), (5, true, 201), (6, true, 69), (7, true, 431), (8, true, 195), (9, true, 342), (10, true, 408), (11, true, 339), (12, true, 68), (13, true, 23), (14, true, 23), (15, true, 23), (16, true, 23), (17, true, 23), (18, true, 23), (19, true, 23), (20, true, 23), (21, true, 23), (22, true, 238), (23, true, 23), (24, true, 23), (25, true, 23), (26, true, 23), (27, true, 238), (28, true, 23), (29, true, 238), (30, true, 23), (31, true, 23), (32, true, 23), (33, true, 23), (34, true, 340), (35, true, 136), (36, true, 23), (37, true, 23), (38, true, 23), (39, true, 23), (40, true, 23), (41, true, 23), (42, true, 23), (43, true, 23), (44, true, 23), (45, true, 11), (46, true, 12), (48, true, 23), (53, true, 408), (54, true, 238), (55, true, 23), (56, true, 23), (57, true, 23), (58, true, 23), (59, true, 238), (60, true, 23), (61, true, 238), (62, true, 23), (63, true, 23), (64, true, 23), (65, true, 23), (66, true, 68), (67, true, 408), (68, true, 23), (69, true, 23), (70, true, 23), (71, true, 23), (72, true, 23), (73, true, 23), (74, true, 23), (75, true, 23), (76, true, 23), (77, true, 23), (78, true, 23), (79, true, 170), (80, true, 68), (81, true, 102), (82, true, 431), (83, true, 181), (84, true, 23), (85, true, 408), (86, true, 68), (87, true, 238), (88, true, 23), (89, true, 23), (90, true, 23), (91, true, 66), (92, true, 58), (93, true, 170), (94, true, 408), (95, true, 12), (96, true, 23), (97, true, 45), (98, true, 193), (99, true, 431), (100, true, 135), (101, true, 148), (102, true, 23), (103, true, 23), (104, true, 272), (105, true, 204), (106, true, 247), (107, true, 229), (108, true, 17), (109, true, 6), (110, true, 408), (111, true, 68), (112, true, 23), (113, true, 68), (114, true, 408), (115, true, 23), (116, true, 23), (117, true, 23), (118, true, 23), (119, true, 23), (120, true, 23), (121, true, 238), (122, true, 431), (123, true, 431), (124, true, 431), (125, true, 431), (126, true, 408), (127, true, 23), (134, true, 408)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t6_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t6_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 6 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 6 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(1164, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1134, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1132, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t6_sparse5)
    (cert := [(10, true, 1), (47, true, 1), (49, true, 1), (50, true, 1), (51, true, 1), (52, true, 1), (125, true, 1), (129, false, 1), (133, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t6_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
