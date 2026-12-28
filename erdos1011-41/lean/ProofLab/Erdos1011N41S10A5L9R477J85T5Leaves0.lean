import ProofLab.Erdos1011N41S10A5L9R477J85T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 5 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 5 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t5_sparse0)
    (cert := [(1, true, 8), (3, true, 8), (7, true, 8), (8, true, 8), (11, true, 8), (15, true, 8), (17, true, 8), (18, true, 12), (19, true, 3), (20, true, 8), (21, true, 8), (22, true, 4), (23, true, 3), (25, true, 3), (31, true, 96), (34, true, 3), (37, true, 20), (41, true, 8), (42, true, 4), (43, true, 8), (44, true, 3), (46, true, 5), (48, true, 8), (49, true, 5), (50, true, 5), (52, true, 20), (57, true, 20), (59, true, 8), (60, true, 8), (61, true, 4), (62, true, 8), (63, true, 8), (64, true, 4), (65, true, 40), (71, true, 3), (81, true, 3), (83, true, 5), (84, true, 8), (85, true, 8), (86, true, 2), (91, true, 3), (95, true, 3), (96, true, 5), (97, true, 2), (98, true, 8), (99, true, 8), (105, true, 3), (108, true, 7), (110, true, 8), (111, true, 4), (114, false, 96)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t5_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 5 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 5 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t5_sparse0)
    (cert := [(0, true, 826), (2, true, 286), (4, true, 642), (5, true, 184), (6, true, 546), (7, true, 254), (8, true, 470), (9, true, 248), (10, true, 826), (12, true, 140), (13, true, 286), (14, true, 826), (15, true, 578), (16, true, 826), (17, true, 718), (18, true, 36), (19, true, 377), (21, true, 280), (23, true, 377), (24, true, 108), (25, true, 377), (26, true, 108), (27, true, 108), (28, true, 108), (29, true, 108), (30, true, 108), (32, true, 718), (33, true, 108), (34, true, 184), (35, true, 193), (36, true, 108), (38, true, 280), (39, true, 108), (40, true, 108), (41, true, 388), (44, true, 377), (45, true, 108), (47, true, 265), (49, true, 148), (50, true, 718), (51, true, 108), (53, true, 280), (54, true, 108), (55, true, 108), (56, true, 108), (58, true, 280), (59, true, 210), (60, true, 178), (63, true, 280), (66, true, 438), (67, true, 158), (68, true, 438), (69, true, 108), (70, true, 36), (71, true, 341), (72, true, 108), (73, true, 108), (74, true, 108), (75, true, 108), (76, true, 108), (77, true, 76), (78, true, 32), (79, true, 108), (80, true, 108), (81, true, 377), (82, true, 108), (83, true, 413), (84, true, 718), (87, true, 108), (88, true, 6), (89, true, 102), (90, true, 108), (91, true, 341), (92, true, 36), (93, true, 108), (94, true, 377), (98, true, 341), (99, true, 790), (100, true, 108), (101, true, 108), (102, true, 108), (103, true, 108), (104, true, 108), (106, true, 280), (107, true, 97), (109, true, 826), (110, true, 826), (111, true, 826), (112, true, 718), (113, true, 108), (114, true, 718)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R477J85t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
