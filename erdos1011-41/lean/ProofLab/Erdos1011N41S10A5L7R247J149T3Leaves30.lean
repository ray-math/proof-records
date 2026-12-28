import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse30

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf60 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse30)
    (cert := [(0, true, 24), (4, true, 22), (6, true, 4), (7, true, 2), (9, true, 22), (10, true, 176), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 22), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 11), (24, true, 2), (25, true, 22), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 11), (30, true, 2), (32, true, 11), (33, true, 2), (34, true, 2), (35, true, 22), (36, true, 22), (37, true, 2), (38, true, 22), (39, true, 2), (40, true, 22), (42, true, 44), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 22), (53, true, 22), (54, true, 176), (55, true, 164), (56, true, 176), (57, true, 2), (58, true, 154), (62, true, 2), (63, true, 374), (64, true, 11), (66, true, 2), (67, true, 22), (68, true, 2), (69, true, 20), (70, true, 2), (71, true, 22), (72, true, 2), (73, true, 2), (75, true, 11), (76, true, 2), (79, true, 11), (80, true, 2), (81, true, 2), (82, true, 22), (83, true, 22), (84, true, 2), (85, true, 22), (86, true, 2), (87, true, 22), (88, true, 44), (90, true, 2), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 2), (95, true, 2), (96, true, 2), (97, true, 2), (98, true, 2), (99, true, 2), (100, true, 2), (101, true, 11), (103, true, 22), (104, true, 22), (106, true, 9), (107, true, 24), (109, true, 22), (110, true, 2), (111, true, 22), (112, true, 44), (115, true, 11), (116, true, 2), (117, true, 2), (118, true, 2), (119, true, 9), (120, true, 11), (121, true, 13), (122, true, 2), (124, true, 11), (125, true, 24), (126, true, 4), (127, true, 3), (128, true, 2), (130, true, 2), (131, true, 22), (132, true, 2), (133, true, 22), (134, true, 44), (135, true, 22), (136, true, 44), (138, true, 2), (139, true, 22), (140, true, 44), (141, true, 2), (143, true, 44), (144, true, 2), (145, true, 2), (146, true, 2), (147, true, 2), (148, true, 2), (149, true, 2), (151, true, 11), (152, true, 24), (153, true, 24), (154, true, 24), (155, true, 178), (156, true, 22), (157, true, 2), (159, true, 44), (161, false, 374), (162, true, 560), (164, false, 154)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse30_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf61 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse30)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (23, true, 2), (29, true, 2), (31, true, 2), (41, true, 2), (53, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (63, true, 2), (65, true, 2), (74, true, 2), (77, true, 4), (78, true, 4), (89, true, 2), (102, true, 2), (105, true, 2), (108, true, 2), (113, true, 2), (114, true, 2), (119, true, 4), (123, true, 2), (124, true, 2), (125, true, 4), (129, true, 2), (134, true, 2), (137, true, 2), (140, true, 2), (142, true, 2), (150, true, 1), (153, true, 2), (155, true, 2), (160, true, 4), (161, false, 2), (162, true, 2), (164, true, 6), (165, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse30_subset r hr


end ProofLab.Erdos1011N41
