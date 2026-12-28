import ProofLab.Erdos1011N41S10A5L7R1013J405T3Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R1013J405t3_sparse5)
    (cert := [(0, true, 250), (1, true, 195), (3, true, 250), (4, true, 195), (5, true, 195), (6, true, 195), (7, true, 195), (8, true, 50), (9, true, 5), (10, true, 100), (11, true, 100), (12, true, 55), (13, true, 193), (14, true, 107), (16, true, 100), (17, true, 100), (19, true, 150), (20, true, 150), (21, true, 55), (22, true, 55), (23, true, 55), (26, true, 55), (28, true, 30), (29, true, 25), (30, true, 55), (31, true, 55), (33, true, 55), (36, true, 245), (37, true, 55), (39, true, 145), (40, true, 55), (41, true, 55), (42, true, 10), (43, true, 30), (44, true, 15), (46, true, 55), (47, true, 50), (48, true, 100), (49, true, 190), (50, true, 100), (52, true, 138), (53, true, 162), (55, true, 55), (56, true, 55), (57, true, 55), (58, true, 20), (60, true, 35), (61, true, 12), (62, true, 69), (63, true, 24), (64, true, 107), (65, true, 12), (66, true, 200), (67, true, 55), (68, true, 55), (71, true, 55), (72, true, 55), (73, true, 55), (74, true, 20), (75, true, 35), (77, true, 55), (78, true, 30), (79, true, 25), (80, true, 195), (81, true, 55), (84, true, 55), (85, true, 55), (87, true, 55), (88, true, 55), (89, true, 55), (91, true, 55), (94, true, 55), (96, true, 55), (99, true, 50), (100, true, 5), (101, true, 55), (103, true, 55), (104, true, 25), (105, true, 30), (107, true, 100), (109, true, 250), (110, true, 250), (111, true, 250), (112, true, 250), (113, true, 250), (114, true, 250), (115, true, 155), (116, true, 195), (117, true, 55), (118, true, 245), (119, false, 50), (120, false, 190), (122, true, 195)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R1013J405t3_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R1013J405t3_sparse5)
    (cert := [(0, true, 703), (2, true, 534), (3, true, 169), (4, true, 534), (5, true, 534), (7, true, 534), (8, true, 101), (9, true, 68), (10, true, 301), (11, true, 301), (12, true, 169), (13, true, 437), (14, true, 233), (15, true, 233), (16, true, 301), (17, true, 301), (18, true, 99), (19, true, 402), (20, true, 402), (21, true, 169), (22, true, 169), (24, true, 115), (25, true, 54), (26, true, 27), (27, true, 142), (28, true, 169), (30, true, 169), (31, true, 27), (32, true, 142), (34, true, 54), (35, true, 115), (36, true, 635), (38, true, 602), (40, true, 169), (41, true, 169), (42, true, 169), (45, true, 169), (47, true, 101), (48, true, 301), (49, true, 649), (50, true, 301), (51, true, 99), (52, true, 402), (53, true, 402), (54, true, 534), (55, true, 169), (56, true, 169), (57, true, 169), (59, true, 81), (60, true, 88), (62, true, 68), (65, true, 534), (66, true, 602), (67, true, 169), (69, true, 169), (70, true, 169), (72, true, 169), (73, true, 169), (75, true, 169), (76, true, 169), (79, true, 169), (81, true, 142), (82, true, 27), (83, true, 169), (85, true, 27), (86, true, 142), (87, true, 169), (88, true, 169), (90, true, 169), (92, true, 108), (93, true, 61), (95, true, 169), (96, true, 74), (97, true, 95), (98, true, 169), (102, true, 169), (103, true, 169), (106, true, 169), (107, true, 301), (108, true, 703), (109, true, 703), (110, true, 703), (111, true, 703), (112, true, 101), (113, true, 703), (114, true, 703), (115, true, 804), (116, true, 534), (117, true, 169), (118, true, 635), (119, false, 101), (120, false, 649), (121, true, 534)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R1013J405t3_sparse5_subset r hr


end ProofLab.Erdos1011N41
