import ProofLab.Erdos1011N41S10A5L7R255J149T2Sparse27

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf54 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(696, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse27)
    (cert := [(2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 12), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (13, true, 12), (14, true, 6), (15, true, 6), (44, true, 5), (57, true, 12), (58, true, 6), (68, true, 6), (77, true, 3), (78, true, 2), (91, true, 6), (92, true, 6), (93, true, 6), (95, true, 6), (96, true, 6), (101, true, 5), (102, true, 6), (112, true, 6), (114, true, 6), (115, true, 6), (116, true, 12), (120, true, 1), (121, true, 4), (125, true, 5), (127, true, 1), (128, true, 3), (129, true, 1), (138, true, 2), (139, true, 1), (143, true, 6), (144, true, 6), (148, true, 12), (149, true, 24), (150, true, 18), (151, true, 6), (152, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse27_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf55 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(696, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(696, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse27)
    (cert := [(0, true, 9630), (1, true, 405), (5, true, 8859), (6, true, 8454), (7, true, 9630), (10, true, 3612), (11, true, 9630), (12, true, 2340), (13, true, 8832), (15, true, 6519), (16, true, 27), (17, true, 27), (18, true, 771), (19, true, 27), (20, true, 27), (21, true, 771), (22, true, 27), (23, true, 27), (24, true, 27), (25, true, 771), (26, true, 771), (27, true, 771), (28, true, 27), (29, true, 1104), (30, true, 1104), (31, true, 798), (32, true, 27), (33, true, 1104), (34, true, 798), (35, true, 798), (36, true, 798), (37, true, 798), (38, true, 1104), (39, true, 27), (40, true, 771), (41, true, 798), (42, true, 771), (43, true, 27), (44, true, 5897), (45, true, 771), (46, true, 798), (47, true, 771), (48, true, 798), (49, true, 798), (50, true, 771), (51, true, 798), (52, true, 771), (53, true, 771), (54, true, 771), (55, true, 27), (56, true, 1104), (58, true, 4416), (59, true, 798), (60, true, 27), (61, true, 1104), (62, true, 798), (63, true, 798), (64, true, 798), (65, true, 798), (66, true, 1104), (67, true, 27), (69, true, 5220), (70, true, 8832), (71, true, 8832), (72, true, 8526), (73, true, 771), (74, true, 798), (75, true, 771), (76, true, 27), (78, true, 5897), (79, true, 771), (80, true, 798), (81, true, 771), (82, true, 798), (83, true, 798), (84, true, 771), (85, true, 798), (86, true, 351), (87, true, 420), (88, true, 771), (89, true, 771), (90, true, 27), (91, true, 8832), (92, true, 8832), (93, true, 8220), (94, true, 1437), (95, true, 8499), (96, true, 7728), (97, true, 2208), (98, true, 798), (99, true, 2208), (100, true, 27), (101, true, 5897), (102, true, 7728), (103, true, 2208), (104, true, 798), (105, true, 2208), (106, true, 798), (107, true, 393), (108, true, 405), (109, true, 2208), (110, true, 798), (111, true, 1104), (112, true, 8526), (113, true, 1410), (114, true, 9603), (115, true, 7062), (117, true, 2208), (118, true, 1104), (119, true, 27), (120, true, 2935), (121, true, 2962), (122, true, 771), (123, true, 798), (124, true, 771), (125, true, 5897), (126, true, 27), (127, true, 2935), (129, true, 2962), (130, true, 771), (131, true, 798), (132, true, 771), (133, true, 798), (134, true, 771), (135, true, 96), (136, true, 675), (137, true, 1104), (138, true, 377), (139, true, 2935), (140, true, 9630), (141, true, 9603), (142, true, 9603), (143, true, 9603), (144, true, 8832), (145, true, 27), (146, true, 771), (149, true, 14457), (150, true, 25884), (151, true, 3312), (152, true, 31410)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse27_subset r hr


end ProofLab.Erdos1011N41
