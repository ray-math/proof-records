import ProofLab.Erdos1011N41S10A5L5R255J101T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t5_sparse0)
    (cert := [(0, true, 5), (1, true, 620), (2, true, 65), (3, true, 1023), (4, true, 1023), (5, true, 1028), (6, true, 938), (7, true, 993), (8, true, 5), (9, true, 910), (10, true, 90), (11, true, 35), (12, true, 905), (13, true, 113), (14, true, 933), (15, true, 988), (16, true, 123), (17, true, 90), (18, true, 35), (19, true, 933), (20, true, 341), (21, true, 5), (22, true, 5), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 5), (27, true, 5), (28, true, 5), (29, true, 5), (30, true, 5), (31, true, 5), (32, true, 5), (33, true, 5), (34, true, 194), (35, true, 194), (36, true, 194), (37, true, 5), (38, true, 5), (39, true, 5), (40, true, 5), (41, true, 5), (42, true, 5), (43, true, 5), (44, true, 682), (45, true, 682), (46, true, 5), (47, true, 5), (48, true, 5), (49, true, 194), (50, true, 5), (51, true, 5), (52, true, 5), (53, true, 5), (54, true, 5), (55, true, 5), (56, true, 5), (57, true, 5), (58, true, 194), (59, true, 194), (60, true, 194), (61, true, 5), (62, true, 5), (63, true, 5), (64, true, 5), (65, true, 5), (66, true, 5), (67, true, 5), (68, true, 1023), (69, true, 341), (70, true, 5), (71, true, 5), (72, true, 5), (73, true, 194), (74, true, 5), (75, true, 5), (76, true, 5), (77, true, 5), (78, true, 5), (79, true, 5), (80, true, 5), (81, true, 5), (82, true, 446), (83, true, 834), (84, true, 278), (85, true, 834), (86, true, 446), (87, true, 278), (88, true, 388), (89, true, 779), (90, true, 779), (91, true, 388), (92, true, 5), (93, true, 1023), (94, true, 341), (95, true, 5), (96, true, 5), (97, true, 5), (98, true, 1023), (99, true, 341), (100, true, 5), (101, true, 5), (102, true, 5), (103, true, 1023), (104, true, 341), (105, true, 341), (106, true, 1023), (107, true, 5), (108, true, 834), (109, true, 252), (110, true, 472), (111, true, 388), (112, true, 388), (113, true, 194), (114, true, 388), (115, true, 194), (116, true, 5), (117, true, 5), (118, true, 5), (119, true, 194), (120, true, 488), (121, true, 963), (122, true, 1028), (123, true, 95), (124, true, 403), (125, true, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
