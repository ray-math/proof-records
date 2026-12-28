import ProofLab.Erdos1011N41S10A5L7R247J149T4Sparse18

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse18)
    (cert := [(0, true, 1606), (1, true, 726), (4, true, 1606), (7, true, 506), (8, true, 66), (9, true, 946), (10, true, 528), (11, true, 1082), (12, true, 1166), (13, true, 1606), (14, true, 1672), (15, true, 66), (16, true, 1144), (17, true, 66), (18, true, 66), (19, true, 66), (20, true, 590), (22, true, 66), (23, true, 66), (24, true, 66), (25, true, 66), (26, true, 66), (27, true, 66), (28, true, 803), (29, true, 66), (30, true, 590), (31, true, 66), (32, true, 66), (33, true, 803), (34, true, 66), (35, true, 803), (36, true, 66), (37, true, 66), (38, true, 66), (39, true, 590), (41, true, 492), (42, true, 98), (43, true, 66), (44, true, 590), (45, true, 66), (46, true, 590), (47, true, 426), (48, true, 1606), (49, true, 164), (50, true, 66), (51, true, 66), (52, true, 66), (53, true, 66), (54, true, 22), (55, true, 44), (56, true, 66), (57, true, 66), (58, true, 66), (59, true, 66), (60, true, 2426), (61, true, 1672), (62, true, 1672), (63, true, 1672), (64, true, 803), (65, true, 10784), (67, true, 66), (69, true, 590), (70, true, 66), (71, true, 66), (72, true, 803), (73, true, 66), (74, true, 803), (75, true, 66), (76, true, 66), (77, true, 66), (78, true, 590), (79, true, 164), (80, true, 426), (81, true, 66), (82, true, 590), (84, true, 66), (86, true, 590), (88, true, 2196), (89, true, 66), (90, true, 66), (91, true, 66), (92, true, 66), (93, true, 66), (94, true, 66), (95, true, 66), (96, true, 66), (97, true, 66), (98, true, 66), (99, true, 66), (100, true, 737), (101, true, 66), (102, true, 590), (103, true, 590), (104, true, 803), (105, true, 1606), (107, true, 590), (108, true, 66), (110, true, 590), (112, true, 2196), (113, true, 803), (114, true, 66), (115, true, 66), (116, true, 1672), (117, true, 737), (118, true, 803), (119, true, 66), (120, true, 803), (121, true, 1606), (122, true, 66), (123, true, 66), (124, true, 590), (125, true, 66), (126, true, 590), (127, true, 2196), (128, true, 590), (129, true, 1344), (130, true, 852), (131, true, 66), (132, true, 590), (135, true, 2196), (137, true, 66), (139, true, 2196), (140, true, 66), (141, true, 66), (142, true, 66), (143, true, 66), (144, true, 66), (145, true, 44), (146, true, 22), (147, true, 590), (148, true, 213), (149, true, 1606), (150, true, 1606), (151, true, 1672), (152, true, 1672), (153, true, 1606), (154, true, 66), (157, false, 66), (159, false, 66), (161, true, 5016), (162, false, 2426), (163, false, 10784)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse18_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse18)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (13, true, 10), (14, true, 10), (16, true, 10), (21, true, 2), (28, true, 5), (30, true, 2), (33, true, 5), (35, true, 5), (40, true, 2), (42, true, 2), (44, true, 2), (46, true, 2), (47, true, 4), (48, true, 8), (60, true, 50), (61, true, 10), (62, true, 10), (63, true, 10), (64, true, 5), (66, true, 10), (68, true, 2), (72, true, 5), (74, true, 5), (78, true, 2), (80, true, 2), (83, true, 2), (85, true, 2), (87, true, 12), (100, true, 5), (102, true, 2), (103, true, 2), (104, true, 5), (105, true, 10), (106, true, 2), (109, true, 2), (111, true, 12), (113, true, 5), (116, true, 10), (117, true, 5), (118, true, 5), (120, true, 5), (121, true, 10), (124, true, 2), (126, true, 2), (127, true, 12), (128, true, 2), (129, true, 8), (130, true, 4), (133, true, 2), (134, true, 8), (136, true, 4), (138, true, 12), (147, true, 2), (148, true, 3), (149, true, 10), (151, true, 8), (152, true, 10), (161, true, 30), (162, false, 50), (163, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse18_subset r hr


end ProofLab.Erdos1011N41
