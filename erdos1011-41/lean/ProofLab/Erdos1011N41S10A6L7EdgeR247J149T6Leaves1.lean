import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T6Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t6_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 6 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 6 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t6_sparse1)
    (cert := [(0, true, 224), (2, true, 42), (3, true, 84), (4, true, 42), (6, true, 224), (7, true, 70), (8, true, 196), (9, true, 112), (10, true, 14), (11, true, 224), (14, true, 14), (15, true, 224), (16, true, 62), (17, true, 210), (18, true, 210), (19, true, 224), (20, true, 224), (21, true, 224), (22, true, 14), (23, true, 14), (24, true, 14), (25, true, 14), (26, true, 14), (27, true, 14), (28, true, 14), (29, true, 14), (30, true, 14), (31, true, 105), (33, true, 14), (34, true, 14), (35, true, 14), (36, true, 14), (38, true, 105), (39, true, 14), (40, true, 105), (41, true, 14), (42, true, 14), (43, true, 14), (44, true, 60), (45, true, 60), (46, true, 14), (47, true, 14), (48, true, 14), (49, true, 14), (50, true, 14), (53, true, 210), (54, true, 14), (55, true, 105), (56, true, 14), (57, true, 14), (58, true, 14), (59, true, 14), (61, true, 105), (62, true, 14), (63, true, 28), (65, true, 105), (66, true, 14), (67, true, 14), (68, true, 14), (70, true, 120), (71, true, 14), (72, true, 14), (73, true, 14), (74, true, 14), (75, true, 14), (76, true, 105), (78, true, 14), (80, true, 105), (81, true, 210), (83, true, 14), (85, true, 120), (87, true, 105), (89, true, 14), (90, true, 14), (91, true, 14), (92, true, 210), (94, true, 105), (95, true, 14), (96, true, 105), (97, true, 210), (98, true, 14), (99, true, 91), (100, true, 14), (101, true, 120), (104, true, 134), (105, true, 30), (106, true, 90), (107, true, 14), (109, true, 120), (112, true, 30), (113, true, 210), (114, true, 90), (116, true, 14), (117, true, 14), (118, true, 14), (119, true, 14), (120, true, 14), (121, true, 60), (122, true, 45), (123, true, 182), (124, true, 126), (125, true, 210), (126, true, 148), (127, true, 210), (128, true, 14), (129, true, 28), (131, true, 210)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t6_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t6_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 6 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 6 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t6_sparse1)
    (cert := [(0, true, 14), (1, true, 6), (3, true, 14), (4, true, 8), (5, true, 14), (6, true, 14), (7, true, 6), (8, true, 14), (9, true, 8), (11, true, 6), (12, true, 14), (13, true, 8), (15, true, 14), (17, true, 14), (18, true, 14), (19, true, 14), (20, true, 14), (21, true, 14), (32, true, 7), (37, true, 7), (40, true, 7), (44, true, 6), (51, true, 14), (52, true, 14), (55, true, 7), (60, true, 7), (64, true, 7), (69, true, 6), (77, true, 7), (79, true, 14), (82, true, 7), (84, true, 4), (86, true, 2), (88, true, 7), (93, true, 14), (94, true, 7), (96, true, 7), (97, true, 7), (99, true, 14), (102, true, 6), (103, true, 6), (106, true, 6), (108, true, 6), (110, true, 8), (111, true, 4), (115, true, 8), (121, true, 3), (122, true, 4), (126, true, 14), (130, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t6_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
