import ProofLab.Erdos1011N41S10A5L7R1013J405T3Sparse13

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩, ⟨[(430, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩, ⟨[(430, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R1013J405t3_sparse13)
    (cert := [(1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 5), (7, true, 5), (8, true, 5), (9, true, 10), (10, true, 5), (11, true, 5), (12, true, 10), (13, true, 5), (14, true, 10), (15, true, 10), (17, true, 5), (18, true, 5), (20, true, 3), (21, true, 6), (22, true, 6), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 5), (27, true, 5), (47, true, 10), (48, true, 10), (52, true, 10), (64, true, 5), (66, true, 5), (67, true, 3), (68, true, 6), (69, true, 6), (77, true, 1), (79, true, 11), (81, true, 10), (132, true, 5), (137, true, 10), (139, true, 10), (153, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R1013J405t3_sparse13_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R1013J405t3_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 1013 405 3 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R1013J405t3_sparse13)
    (cert := [(0, true, 353), (1, true, 238), (9, true, 238), (12, true, 255), (16, true, 98), (17, true, 168), (18, true, 168), (19, true, 98), (20, true, 186), (21, true, 159), (22, true, 159), (23, true, 168), (24, true, 168), (25, true, 168), (26, true, 168), (27, true, 168), (28, true, 17), (29, true, 17), (30, true, 98), (31, true, 17), (32, true, 17), (33, true, 54), (34, true, 44), (35, true, 72), (36, true, 43), (37, true, 98), (38, true, 17), (39, true, 17), (40, true, 31), (41, true, 67), (42, true, 17), (43, true, 17), (44, true, 98), (45, true, 115), (46, true, 98), (49, true, 255), (50, true, 17), (51, true, 336), (53, true, 17), (54, true, 87), (55, true, 11), (56, true, 17), (57, true, 98), (58, true, 89), (59, true, 26), (60, true, 53), (61, true, 45), (62, true, 255), (63, true, 452), (64, true, 168), (65, true, 307), (66, true, 168), (67, true, 71), (68, true, 257), (69, true, 176), (70, true, 17), (71, true, 17), (72, true, 17), (73, true, 98), (74, true, 98), (75, true, 98), (76, true, 98), (77, true, 72), (78, true, 81), (79, true, 327), (80, true, 17), (81, true, 336), (82, true, 17), (83, true, 1027), (84, true, 17), (85, true, 17), (86, true, 17), (87, true, 17), (88, true, 17), (89, true, 17), (90, true, 17), (91, true, 98), (92, true, 115), (93, true, 98), (94, true, 115), (95, true, 115), (96, true, 98), (97, true, 115), (98, true, 98), (99, true, 17), (100, true, 17), (101, true, 238), (102, true, 17), (103, true, 17), (104, true, 17), (105, true, 17), (106, true, 17), (107, true, 17), (108, true, 17), (109, true, 98), (110, true, 115), (111, true, 98), (112, true, 115), (113, true, 115), (114, true, 42), (115, true, 56), (116, true, 115), (117, true, 98), (118, true, 17), (119, true, 17), (120, true, 17), (121, true, 17), (122, true, 17), (123, true, 17), (124, true, 17), (125, true, 17), (126, true, 98), (127, true, 115), (128, true, 98), (129, true, 115), (130, true, 98), (131, true, 17), (132, true, 168), (133, true, 98), (134, true, 336), (135, true, 336), (136, true, 336), (137, true, 336), (138, true, 353), (139, true, 353), (140, true, 353), (141, true, 238), (142, true, 98), (143, true, 17), (144, true, 255), (145, true, 255), (146, false, 307), (147, false, 452), (149, false, 17), (151, false, 1027), (152, true, 238)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R1013J405t3_sparse13_subset r hr


end ProofLab.Erdos1011N41
