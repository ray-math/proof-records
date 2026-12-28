import ProofLab.Erdos1011N41S10A5L7R247J149T4Sparse25

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf50 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse25)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (11, true, 16), (13, true, 2), (17, true, 2), (24, true, 1), (26, true, 2), (30, true, 1), (32, true, 1), (35, true, 2), (36, true, 2), (38, true, 2), (40, true, 2), (41, true, 4), (51, true, 2), (52, true, 12), (53, true, 16), (54, true, 16), (56, true, 14), (58, true, 34), (60, true, 1), (62, true, 2), (67, true, 1), (69, true, 1), (72, true, 2), (75, true, 2), (77, true, 2), (80, true, 2), (82, true, 4), (96, true, 1), (97, true, 2), (100, true, 2), (101, true, 1), (102, true, 1), (103, true, 1), (104, true, 2), (107, true, 2), (108, true, 4), (110, true, 1), (114, true, 2), (115, true, 1), (118, true, 1), (119, true, 2), (120, true, 1), (124, true, 2), (126, true, 2), (128, true, 4), (130, true, 2), (132, true, 4), (136, true, 2), (137, true, 4), (140, true, 4), (147, true, 1), (151, true, 2), (152, true, 2), (153, true, 16), (154, true, 2), (156, true, 46), (157, false, 14), (158, false, 34)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse25_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf51 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse25)
    (cert := [(0, true, 165), (2, true, 70), (3, true, 160), (4, true, 30), (5, true, 95), (6, true, 95), (7, true, 133), (8, true, 130), (9, true, 160), (10, true, 15), (11, true, 985), (12, true, 10), (13, true, 125), (14, true, 5), (15, true, 5), (16, true, 5), (17, true, 32), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 5), (22, true, 5), (23, true, 5), (24, true, 80), (25, true, 5), (26, true, 32), (27, true, 5), (28, true, 5), (29, true, 5), (30, true, 80), (31, true, 5), (32, true, 80), (33, true, 5), (34, true, 5), (35, true, 32), (36, true, 32), (37, true, 5), (38, true, 32), (39, true, 5), (40, true, 32), (41, true, 192), (42, true, 5), (43, true, 5), (44, true, 5), (45, true, 5), (46, true, 5), (47, true, 5), (48, true, 5), (49, true, 5), (50, true, 5), (51, true, 160), (52, true, 765), (53, true, 990), (54, true, 985), (55, true, 5), (56, true, 825), (57, true, 5), (59, true, 160), (60, true, 80), (61, true, 5), (63, true, 32), (64, true, 5), (65, true, 5), (66, true, 5), (67, true, 80), (68, true, 5), (69, true, 80), (70, true, 5), (71, true, 5), (73, true, 32), (74, true, 32), (76, true, 5), (78, true, 32), (79, true, 5), (81, true, 32), (83, true, 96), (84, true, 96), (85, true, 5), (86, true, 5), (87, true, 5), (88, true, 5), (89, true, 5), (90, true, 5), (91, true, 5), (92, true, 5), (93, true, 5), (94, true, 5), (95, true, 5), (96, true, 80), (98, true, 32), (99, true, 32), (101, true, 80), (102, true, 80), (103, true, 80), (105, true, 32), (106, true, 5), (107, true, 32), (109, true, 192), (110, true, 80), (111, true, 5), (112, true, 5), (113, true, 5), (114, true, 165), (115, true, 70), (116, true, 5), (117, true, 5), (118, true, 80), (119, true, 165), (120, true, 70), (121, true, 5), (122, true, 5), (123, true, 32), (125, true, 5), (126, true, 32), (127, true, 96), (129, true, 96), (130, true, 32), (131, true, 64), (133, true, 128), (134, true, 5), (135, true, 32), (138, true, 192), (139, true, 5), (140, true, 192), (141, true, 5), (142, true, 5), (143, true, 5), (144, true, 5), (145, true, 5), (146, true, 5), (148, true, 32), (149, true, 48), (150, true, 165), (151, true, 165), (152, true, 165), (153, true, 990), (154, true, 160), (155, true, 5), (156, true, 2900), (157, false, 825), (158, true, 160)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse25_subset r hr


end ProofLab.Erdos1011N41
