import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse21

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t2_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t2_sparse21)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (4, true, 16), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (15, true, 2), (21, true, 1), (24, true, 2), (28, true, 1), (30, true, 1), (34, true, 2), (35, true, 2), (36, true, 2), (39, true, 2), (40, true, 4), (45, true, 16), (49, true, 2), (50, true, 16), (51, true, 18), (52, true, 18), (54, true, 34), (55, true, 1), (57, true, 2), (60, true, 1), (62, true, 14), (63, true, 1), (66, true, 2), (67, true, 13), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (73, true, 2), (74, true, 4), (80, true, 1), (81, true, 2), (82, true, 2), (83, true, 1), (84, true, 1), (86, true, 1), (87, true, 2), (89, true, 2), (90, true, 4), (91, true, 1), (96, true, 2), (99, true, 1), (102, true, 14), (103, true, 2), (104, true, 1), (106, true, 2), (108, true, 2), (109, true, 2), (110, true, 4), (111, true, 2), (113, true, 4), (114, true, 2), (115, true, 4), (117, true, 4), (120, true, 1), (121, true, 2), (122, true, 2), (123, true, 18), (124, true, 2), (128, false, 14), (130, false, 34), (131, true, 17), (132, true, 15), (133, false, 16), (135, true, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t2_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t2_sparse21)
    (cert := [(0, true, 40), (1, true, 30), (3, true, 38), (4, true, 270), (5, true, 10), (6, true, 40), (7, true, 34), (8, true, 38), (9, true, 38), (10, true, 10), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 38), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (22, true, 19), (23, true, 2), (24, true, 38), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 19), (29, true, 2), (31, true, 19), (32, true, 2), (33, true, 38), (35, true, 38), (37, true, 38), (38, true, 2), (39, true, 38), (40, true, 76), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 266), (46, true, 40), (47, true, 296), (48, true, 268), (53, true, 2), (54, true, 658), (55, true, 19), (56, true, 2), (57, true, 38), (58, true, 2), (59, true, 2), (60, true, 19), (61, true, 2), (62, true, 232), (63, true, 4), (64, true, 15), (65, true, 2), (66, true, 38), (67, true, 232), (68, true, 40), (69, true, 38), (70, true, 38), (71, true, 38), (72, true, 2), (73, true, 38), (74, true, 76), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (80, true, 19), (81, true, 38), (82, true, 38), (83, true, 38), (85, true, 19), (87, true, 38), (88, true, 2), (89, true, 38), (90, true, 76), (92, true, 19), (93, true, 2), (94, true, 2), (95, true, 2), (96, true, 2), (97, true, 36), (98, true, 19), (100, true, 2), (101, true, 270), (102, true, 257), (103, true, 40), (104, true, 40), (105, true, 17), (107, true, 2), (108, true, 38), (109, true, 38), (110, true, 76), (112, true, 38), (113, true, 76), (114, true, 38), (115, true, 76), (116, true, 2), (117, true, 76), (118, true, 2), (119, true, 2), (120, true, 19), (121, true, 2), (122, true, 38), (123, true, 304), (124, true, 38), (125, true, 38), (126, true, 2), (127, false, 2), (128, false, 232), (130, false, 658), (131, true, 310), (132, true, 548), (133, false, 266), (134, true, 604)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse21_subset r hr


end ProofLab.Erdos1011N41
