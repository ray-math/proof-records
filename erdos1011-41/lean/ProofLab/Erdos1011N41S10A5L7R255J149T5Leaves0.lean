import ProofLab.Erdos1011N41S10A5L7R255J149T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t5_sparse0)
    (cert := [(0, true, 1028), (1, true, 1023), (2, true, 600), (3, true, 968), (4, true, 1023), (5, true, 1028), (6, true, 1018), (7, true, 5), (8, true, 35), (9, true, 10), (10, true, 436), (11, true, 441), (12, true, 993), (13, true, 582), (14, true, 592), (15, true, 1023), (16, true, 1023), (17, true, 341), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 5), (22, true, 5), (23, true, 194), (24, true, 194), (25, true, 194), (26, true, 194), (27, true, 5), (28, true, 5), (29, true, 5), (30, true, 5), (31, true, 1023), (32, true, 341), (33, true, 5), (34, true, 5), (35, true, 5), (36, true, 5), (37, true, 5), (38, true, 5), (39, true, 5), (40, true, 5), (41, true, 194), (42, true, 194), (43, true, 194), (44, true, 194), (45, true, 5), (46, true, 5), (47, true, 5), (48, true, 5), (49, true, 341), (50, true, 1023), (51, true, 5), (52, true, 5), (53, true, 5), (54, true, 5), (55, true, 5), (56, true, 5), (57, true, 5), (58, true, 5), (59, true, 834), (60, true, 556), (61, true, 168), (62, true, 252), (63, true, 446), (64, true, 860), (65, true, 388), (66, true, 682), (67, true, 682), (68, true, 834), (69, true, 724), (70, true, 278), (71, true, 110), (72, true, 388), (73, true, 194), (74, true, 779), (75, true, 779), (76, true, 388), (77, true, 5), (78, true, 388), (79, true, 194), (80, true, 5), (81, true, 5), (82, true, 5), (83, true, 1023), (84, true, 341), (85, true, 682), (86, true, 682), (87, true, 1023), (88, true, 341), (89, true, 5), (90, true, 5), (91, true, 5), (92, true, 5), (93, true, 5), (94, true, 194), (95, true, 488), (96, true, 5), (97, true, 60), (98, true, 1028), (99, true, 423), (100, true, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R255J149t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
