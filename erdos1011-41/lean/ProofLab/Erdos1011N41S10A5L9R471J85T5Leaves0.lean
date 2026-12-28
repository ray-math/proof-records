import ProofLab.Erdos1011N41S10A5L9R471J85T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 5 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 5 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t5_sparse0)
    (cert := [(2, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (13, true, 1), (15, true, 1), (16, true, 3), (18, true, 1), (19, true, 1), (20, true, 1), (22, true, 1), (31, true, 27), (36, true, 4), (41, true, 1), (42, true, 2), (43, true, 1), (44, true, 1), (46, true, 3), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (52, true, 4), (56, true, 3), (57, true, 1), (59, true, 4), (63, true, 1), (64, true, 1), (65, true, 1), (66, true, 1), (67, true, 8), (85, true, 1), (86, true, 1), (87, true, 1), (88, true, 1), (94, true, 1), (95, true, 1), (96, true, 1), (97, true, 1), (105, true, 2), (111, false, 27)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R471J85t5_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 5 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 471 85 5 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R471J85t5_sparse0)
    (cert := [(0, true, 1308), (1, true, 438), (3, true, 1308), (4, true, 438), (5, true, 786), (7, true, 174), (8, true, 432), (9, true, 866), (10, true, 348), (11, true, 1308), (12, true, 1308), (13, true, 960), (14, true, 1308), (15, true, 1134), (16, true, 58), (17, true, 596), (21, true, 442), (23, true, 596), (24, true, 174), (25, true, 174), (26, true, 596), (27, true, 174), (28, true, 174), (29, true, 174), (30, true, 174), (32, true, 1134), (33, true, 174), (34, true, 596), (35, true, 174), (37, true, 442), (38, true, 174), (39, true, 596), (40, true, 174), (41, true, 178), (43, true, 438), (44, true, 356), (45, true, 260), (48, true, 116), (49, true, 538), (50, true, 1134), (51, true, 174), (53, true, 442), (54, true, 174), (55, true, 430), (57, true, 186), (58, true, 174), (60, true, 442), (61, true, 90), (62, true, 84), (65, true, 442), (68, true, 1134), (69, true, 250), (70, true, 250), (71, true, 174), (72, true, 174), (73, true, 174), (74, true, 596), (75, true, 174), (76, true, 174), (77, true, 174), (78, true, 174), (79, true, 174), (80, true, 174), (81, true, 596), (82, true, 174), (83, true, 174), (84, true, 174), (85, true, 116), (87, true, 538), (88, true, 1134), (89, true, 174), (90, true, 596), (91, true, 174), (92, true, 596), (93, true, 174), (95, true, 538), (96, true, 1134), (97, true, 116), (98, true, 174), (99, true, 174), (100, true, 96), (101, true, 78), (102, true, 174), (103, true, 221), (104, true, 375), (106, true, 1308), (107, true, 1308), (108, true, 1308), (109, true, 1134), (110, true, 174), (111, true, 1134)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R471J85t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
