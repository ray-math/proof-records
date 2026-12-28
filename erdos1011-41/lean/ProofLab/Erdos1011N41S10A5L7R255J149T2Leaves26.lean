import ProofLab.Erdos1011N41S10A5L7R255J149T2Sparse26

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf52 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse26)
    (cert := [(0, true, 235), (3, true, 115), (5, true, 105), (6, true, 220), (8, true, 10), (9, true, 220), (10, true, 235), (11, true, 155), (12, true, 44), (13, true, 65), (14, true, 235), (16, true, 61), (18, true, 45), (20, true, 220), (21, true, 115), (22, true, 175), (23, true, 15), (24, true, 44), (25, true, 15), (26, true, 15), (27, true, 15), (28, true, 15), (31, true, 15), (32, true, 44), (34, true, 15), (35, true, 15), (36, true, 15), (37, true, 15), (39, true, 44), (40, true, 15), (41, true, 15), (42, true, 15), (43, true, 44), (44, true, 44), (45, true, 264), (47, true, 15), (48, true, 15), (49, true, 15), (50, true, 15), (51, true, 15), (52, true, 15), (53, true, 15), (54, true, 15), (55, true, 15), (56, true, 15), (57, true, 1540), (59, true, 220), (61, true, 15), (62, true, 44), (64, true, 15), (65, true, 15), (66, true, 15), (67, true, 15), (69, true, 44), (70, true, 15), (71, true, 15), (72, true, 15), (73, true, 44), (74, true, 44), (75, true, 132), (76, true, 132), (77, true, 15), (78, true, 15), (79, true, 15), (80, true, 15), (81, true, 10), (82, true, 5), (83, true, 15), (84, true, 15), (85, true, 15), (86, true, 15), (87, true, 15), (88, true, 1320), (92, true, 220), (94, true, 44), (95, true, 220), (96, true, 15), (98, true, 44), (99, true, 44), (100, true, 264), (103, true, 220), (105, true, 15), (108, true, 15), (109, true, 15), (111, true, 15), (113, true, 220), (116, true, 235), (117, true, 235), (118, true, 15), (119, true, 15), (120, true, 235), (121, true, 1555), (125, true, 44), (126, true, 44), (127, true, 264), (129, true, 15), (130, true, 15), (131, true, 15), (132, true, 44), (133, true, 264), (135, true, 88), (136, true, 176), (137, true, 15), (138, true, 15), (139, true, 15), (140, true, 15), (141, true, 15), (142, true, 5), (143, true, 10), (145, true, 44), (146, true, 66), (147, true, 191), (148, true, 235), (149, true, 225), (150, true, 235), (151, true, 220), (152, true, 15), (153, true, 1540), (154, true, 220), (155, true, 2290), (156, false, 1320)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf53 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(934, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse26)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (4, true, 10), (6, true, 10), (7, true, 10), (13, true, 10), (14, true, 10), (15, true, 5), (16, true, 5), (17, true, 10), (19, true, 5), (20, true, 10), (22, true, 10), (29, true, 5), (30, true, 5), (33, true, 5), (38, true, 5), (46, true, 5), (58, true, 5), (59, true, 10), (60, true, 50), (63, true, 5), (68, true, 5), (76, true, 5), (89, true, 10), (90, true, 10), (91, true, 6), (92, true, 6), (93, true, 3), (95, true, 15), (97, true, 10), (101, true, 5), (102, true, 6), (103, true, 6), (104, true, 3), (106, true, 1), (107, true, 11), (110, true, 10), (112, true, 5), (113, true, 5), (114, true, 5), (115, true, 5), (116, true, 10), (122, true, 5), (123, true, 5), (124, true, 5), (128, true, 5), (134, true, 5), (135, true, 5), (144, true, 5), (149, true, 10), (150, true, 5), (154, true, 10), (156, true, 20), (157, false, 55)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse26_subset r hr


end ProofLab.Erdos1011N41
