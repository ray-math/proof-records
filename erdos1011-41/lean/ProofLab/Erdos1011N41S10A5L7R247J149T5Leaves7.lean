import ProofLab.Erdos1011N41S10A5L7R247J149T5Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t5_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 5 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 5 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t5_sparse7)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (25, true, 1), (30, true, 1), (33, true, 1), (38, true, 2), (49, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 4), (59, true, 2), (60, true, 1), (64, true, 2), (67, true, 1), (71, true, 1), (76, true, 2), (92, true, 1), (93, true, 2), (94, true, 1), (98, true, 2), (101, true, 1), (105, true, 1), (106, true, 2), (109, true, 1), (111, true, 2), (112, true, 1), (117, true, 2), (120, true, 2), (123, true, 2), (126, true, 2), (135, true, 1), (138, true, 2), (139, true, 2), (140, true, 2), (144, true, 2), (146, true, 2), (147, false, 2), (148, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t5_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t5_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 5 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 5 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t5_sparse7)
    (cert := [(0, true, 433), (1, true, 158), (4, true, 408), (5, true, 67), (6, true, 267), (8, true, 208), (9, true, 75), (10, true, 433), (11, true, 141), (12, true, 408), (13, true, 408), (14, true, 333), (15, true, 25), (16, true, 25), (17, true, 25), (18, true, 25), (19, true, 25), (20, true, 25), (21, true, 25), (22, true, 25), (23, true, 25), (24, true, 204), (26, true, 25), (27, true, 25), (28, true, 25), (29, true, 25), (31, true, 204), (32, true, 25), (33, true, 204), (34, true, 25), (35, true, 25), (36, true, 25), (37, true, 25), (39, true, 340), (40, true, 25), (41, true, 25), (42, true, 25), (43, true, 25), (44, true, 25), (45, true, 25), (46, true, 25), (47, true, 25), (48, true, 25), (50, true, 408), (51, true, 229), (52, true, 408), (53, true, 25), (58, true, 25), (59, true, 408), (60, true, 204), (61, true, 25), (62, true, 25), (63, true, 125), (64, true, 204), (65, true, 25), (66, true, 25), (68, true, 204), (69, true, 25), (70, true, 204), (72, true, 25), (73, true, 25), (74, true, 25), (75, true, 25), (76, true, 136), (77, true, 68), (78, true, 136), (79, true, 25), (80, true, 25), (81, true, 25), (82, true, 25), (83, true, 25), (84, true, 25), (85, true, 25), (86, true, 25), (87, true, 25), (88, true, 24), (89, true, 1), (90, true, 25), (91, true, 204), (94, true, 79), (95, true, 433), (96, true, 100), (97, true, 25), (99, true, 340), (100, true, 204), (102, true, 25), (103, true, 25), (104, true, 25), (105, true, 433), (107, true, 179), (108, true, 25), (110, true, 204), (111, true, 229), (112, true, 229), (113, true, 154), (114, true, 25), (115, true, 25), (116, true, 68), (118, true, 272), (119, true, 283), (120, true, 57), (121, true, 25), (122, true, 340), (124, true, 25), (125, true, 68), (127, true, 272), (128, true, 25), (129, true, 25), (130, true, 25), (131, true, 25), (132, true, 25), (133, true, 17), (134, true, 8), (135, true, 170), (136, true, 34), (137, true, 433), (138, true, 433), (139, true, 433), (140, true, 433), (141, true, 408), (142, true, 25), (144, true, 329), (146, true, 408), (147, true, 1045)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t5_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
