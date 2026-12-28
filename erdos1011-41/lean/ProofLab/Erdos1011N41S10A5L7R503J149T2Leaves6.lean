import ProofLab.Erdos1011N41S10A5L7R503J149T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J149t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 149 2 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 149 2 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J149t2_sparse6)
    (cert := [(0, true, 90), (1, true, 66), (2, true, 46), (3, true, 30), (4, true, 82), (5, true, 28), (6, true, 10), (7, true, 90), (8, true, 12), (9, true, 48), (10, true, 44), (11, true, 56), (12, true, 4), (13, true, 94), (14, true, 10), (15, true, 38), (16, true, 90), (17, true, 20), (18, true, 78), (19, true, 74), (20, true, 12), (21, true, 4), (22, true, 4), (23, true, 36), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 4), (28, true, 4), (29, true, 4), (30, true, 4), (31, true, 4), (32, true, 4), (33, true, 4), (34, true, 4), (35, true, 4), (36, true, 4), (37, true, 4), (38, true, 4), (39, true, 4), (40, true, 4), (41, true, 4), (42, true, 4), (43, true, 4), (44, true, 4), (45, true, 4), (46, true, 4), (47, true, 4), (48, true, 4), (49, true, 4), (50, true, 4), (51, true, 4), (52, true, 90), (53, true, 4), (54, true, 36), (55, true, 4), (56, true, 90), (57, true, 94), (58, true, 90), (59, true, 4), (60, true, 90), (61, true, 4), (62, true, 94), (63, true, 90), (64, true, 4), (65, true, 4), (66, true, 36), (67, true, 4), (68, true, 40), (69, true, 4), (70, true, 36), (71, true, 4), (72, true, 36), (73, true, 18), (74, true, 18), (75, true, 90), (76, true, 4), (77, true, 4), (78, true, 4), (79, true, 4), (80, true, 4), (81, true, 4), (82, true, 4), (83, true, 4), (84, true, 4), (85, true, 4), (86, true, 4), (87, true, 4), (88, true, 4), (89, true, 4), (90, true, 90), (91, true, 4), (92, true, 4), (93, true, 4), (94, true, 4), (95, true, 4), (96, true, 4), (97, true, 4), (98, true, 4), (99, true, 4), (100, true, 4), (101, true, 4), (102, true, 4), (103, true, 4), (104, true, 4), (105, true, 4), (106, true, 4), (107, true, 4), (108, true, 4), (109, true, 4), (110, true, 4), (111, true, 4), (112, true, 4), (113, true, 4), (114, true, 2), (115, true, 2), (116, true, 4), (117, true, 4), (118, true, 4), (119, true, 4), (120, true, 4), (121, true, 4), (122, true, 4), (123, true, 4), (124, true, 4), (125, true, 4), (126, true, 18), (127, true, 27), (128, true, 94), (129, true, 64), (130, true, 90), (131, true, 84), (132, true, 90), (133, true, 4), (134, true, 274), (135, true, 94)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R503J149t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
