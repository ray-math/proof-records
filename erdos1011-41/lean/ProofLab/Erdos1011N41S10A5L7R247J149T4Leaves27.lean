import ProofLab.Erdos1011N41S10A5L7R247J149T4Sparse27

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf54 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse27)
    (cert := [(0, true, 368), (1, true, 86), (2, true, 368), (3, true, 160), (4, true, 108), (5, true, 14), (6, true, 881), (7, true, 368), (8, true, 855), (9, true, 513), (10, true, 26), (11, true, 26), (12, true, 26), (13, true, 26), (14, true, 26), (15, true, 26), (16, true, 248), (17, true, 26), (18, true, 26), (19, true, 26), (20, true, 26), (21, true, 248), (22, true, 26), (23, true, 248), (24, true, 26), (25, true, 26), (26, true, 26), (27, true, 26), (28, true, 26), (29, true, 26), (30, true, 342), (31, true, 26), (32, true, 26), (33, true, 22), (34, true, 4), (35, true, 26), (36, true, 26), (37, true, 26), (38, true, 26), (39, true, 26), (40, true, 26), (41, true, 855), (42, true, 855), (43, true, 855), (44, true, 881), (45, true, 26), (46, true, 26), (47, true, 855), (48, true, 855), (49, true, 26), (50, true, 342), (51, true, 855), (52, true, 26), (53, true, 248), (54, true, 26), (55, true, 26), (56, true, 26), (57, true, 26), (58, true, 94), (59, true, 154), (60, true, 26), (61, true, 94), (62, true, 154), (63, true, 26), (64, true, 26), (65, true, 26), (66, true, 26), (67, true, 26), (68, true, 26), (69, true, 342), (70, true, 26), (71, true, 26), (72, true, 26), (73, true, 26), (74, true, 26), (75, true, 26), (76, true, 26), (77, true, 26), (78, true, 18), (79, true, 8), (80, true, 26), (81, true, 26), (82, true, 26), (83, true, 94), (84, true, 94), (85, true, 60), (86, true, 26), (87, true, 342), (88, true, 248), (89, true, 26), (90, true, 342), (91, true, 94), (92, true, 34), (93, true, 120), (94, true, 26), (95, true, 26), (96, true, 26), (97, true, 590), (98, true, 4), (99, true, 22), (100, true, 154), (101, true, 137), (102, true, 111), (103, true, 590), (104, true, 154), (105, true, 26), (106, true, 26), (107, true, 342), (108, true, 26), (109, true, 208), (110, true, 160), (111, true, 26), (112, true, 171), (113, true, 171), (114, true, 26), (115, true, 342), (116, true, 26), (117, true, 26), (118, true, 26), (119, true, 26), (120, true, 26), (121, true, 26), (122, true, 26), (123, true, 77), (124, true, 94), (125, true, 368), (126, true, 368), (127, true, 881), (128, true, 881), (129, true, 342), (130, true, 26), (131, true, 3446), (132, true, 1710), (133, true, 855), (134, true, 342)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse27_subset r hr


end ProofLab.Erdos1011N41
