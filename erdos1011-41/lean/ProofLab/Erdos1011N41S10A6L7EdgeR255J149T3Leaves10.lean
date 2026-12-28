import ProofLab.Erdos1011N41S10A6L7EdgeR255J149T3Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R255J149t3_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 255 149 3 ++ [⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse10)
    (cert := [(0, true, 5740), (1, true, 2968), (2, true, 1582), (3, true, 1582), (4, true, 5278), (5, true, 2114), (6, true, 2772), (7, true, 5740), (8, true, 3164), (9, true, 5278), (10, true, 5278), (11, true, 5740), (12, true, 5740), (13, true, 5740), (14, true, 462), (15, true, 462), (16, true, 462), (17, true, 462), (18, true, 462), (19, true, 462), (20, true, 462), (21, true, 462), (22, true, 812), (23, true, 812), (24, true, 462), (25, true, 812), (26, true, 462), (27, true, 462), (28, true, 462), (29, true, 462), (30, true, 812), (31, true, 462), (32, true, 462), (33, true, 3770), (34, true, 462), (35, true, 462), (36, true, 462), (37, true, 462), (38, true, 4116), (39, true, 5740), (40, true, 3766), (41, true, 5740), (42, true, 3766), (43, true, 462), (44, true, 812), (45, true, 812), (46, true, 462), (47, true, 812), (48, true, 462), (49, true, 462), (50, true, 462), (51, true, 462), (52, true, 812), (53, true, 462), (54, true, 462), (55, true, 3770), (56, true, 462), (57, true, 462), (58, true, 462), (59, true, 462), (60, true, 462), (61, true, 4466), (62, true, 1624), (63, true, 1162), (64, true, 4928), (65, true, 1624), (66, true, 462), (67, true, 754), (68, true, 3016), (69, true, 2436), (70, true, 3654), (71, true, 462), (72, true, 1218), (73, true, 406), (74, true, 462), (75, true, 462), (76, true, 1624), (77, true, 462), (78, true, 812), (79, true, 1162), (80, true, 4928), (81, true, 1624), (82, true, 1624), (83, true, 812), (84, true, 196), (85, true, 266), (86, true, 754), (87, true, 1508), (88, true, 1508), (89, true, 3770), (90, true, 462), (91, true, 1508), (92, true, 2262), (93, true, 5278), (94, true, 3770), (95, true, 462), (96, true, 266), (97, true, 196), (98, true, 462), (99, true, 462), (100, true, 462), (101, true, 812), (102, true, 1131), (103, true, 696), (104, true, 4158), (105, true, 3696), (106, true, 5278), (107, true, 5278), (108, true, 5278), (109, true, 462), (110, true, 23128)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R255J149t3_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
