import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (3, true, 30), (7, true, 30), (11, true, 26), (12, true, 30), (13, true, 30), (14, true, 30), (15, true, 30), (17, true, 30), (18, true, 30), (19, true, 30), (23, true, 4), (32, true, 15), (35, true, 4), (39, true, 15), (42, true, 15), (45, true, 4), (47, true, 4), (49, true, 2), (50, true, 2), (52, true, 4), (53, true, 26), (54, true, 8), (61, true, 194), (63, true, 30), (64, true, 30), (65, true, 15), (69, true, 4), (73, true, 15), (75, true, 15), (78, true, 4), (79, true, 4), (80, true, 4), (82, true, 4), (84, true, 34), (91, true, 15), (94, true, 4), (96, true, 4), (98, true, 15), (99, true, 30), (101, true, 4), (103, true, 4), (105, true, 34), (108, true, 15), (112, true, 15), (114, true, 30), (118, true, 15), (119, true, 15), (120, true, 30), (123, true, 4), (125, true, 4), (128, true, 34), (129, true, 4), (131, true, 12), (132, true, 22), (133, true, 4), (134, true, 16), (135, true, 18), (137, true, 34), (139, true, 64), (146, true, 4), (147, true, 11), (148, true, 30), (150, true, 30), (151, true, 30), (156, false, 194), (157, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t3_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5)
    (cert := [(0, true, 2450), (1, true, 190), (4, true, 2450), (5, true, 1320), (6, true, 1130), (8, true, 1790), (9, true, 470), (10, true, 132), (11, true, 2450), (12, true, 998), (13, true, 2450), (14, true, 2318), (15, true, 2318), (16, true, 88), (17, true, 2450), (18, true, 2450), (19, true, 1922), (20, true, 132), (21, true, 132), (22, true, 132), (24, true, 238), (25, true, 132), (26, true, 132), (27, true, 132), (28, true, 16), (29, true, 116), (30, true, 132), (31, true, 132), (32, true, 1203), (33, true, 132), (34, true, 238), (36, true, 132), (37, true, 132), (38, true, 132), (40, true, 1203), (41, true, 132), (43, true, 1203), (44, true, 132), (46, true, 238), (48, true, 370), (50, true, 238), (51, true, 132), (52, true, 238), (53, true, 564), (54, true, 2080), (55, true, 132), (56, true, 132), (57, true, 132), (58, true, 132), (59, true, 132), (60, true, 2080), (62, true, 2318), (63, true, 132), (65, true, 1115), (66, true, 88), (67, true, 14736), (68, true, 132), (70, true, 238), (71, true, 132), (72, true, 132), (73, true, 1203), (74, true, 132), (75, true, 1203), (76, true, 132), (77, true, 238), (79, true, 370), (80, true, 238), (81, true, 132), (83, true, 238), (85, true, 2644), (86, true, 132), (87, true, 132), (88, true, 132), (89, true, 132), (90, true, 132), (92, true, 1203), (93, true, 238), (95, true, 370), (97, true, 1115), (99, true, 1966), (100, true, 528), (101, true, 238), (102, true, 132), (104, true, 238), (106, true, 2644), (107, true, 1115), (108, true, 88), (109, true, 132), (110, true, 132), (111, true, 132), (112, true, 2318), (113, true, 264), (115, true, 1027), (116, true, 132), (117, true, 1203), (119, true, 2318), (120, true, 44), (121, true, 1247), (122, true, 132), (123, true, 238), (124, true, 238), (126, true, 2080), (127, true, 564), (129, true, 238), (130, true, 1684), (132, true, 1092), (133, true, 238), (135, true, 2644), (136, true, 132), (138, true, 2644), (140, true, 5050), (141, true, 132), (142, true, 132), (143, true, 132), (144, true, 132), (145, true, 132), (146, true, 238), (147, true, 965), (148, true, 2450), (149, true, 2318), (150, true, 1188), (151, true, 2080), (152, true, 2318), (153, true, 132), (155, true, 2080), (156, true, 2318), (157, false, 132), (158, false, 14736)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse5_subset r hr


end ProofLab.Erdos1011N41
