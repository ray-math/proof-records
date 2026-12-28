import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Sparse89

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf178 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse89)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (3, true, 30), (4, true, 17), (7, true, 38), (8, true, 2), (9, true, 6), (11, true, 8), (13, true, 8), (14, true, 8), (15, true, 8), (16, true, 8), (17, true, 2), (18, true, 6), (19, true, 15), (20, true, 15), (21, true, 8), (22, true, 15), (23, true, 8), (24, true, 4), (25, true, 4), (26, true, 8), (27, true, 8), (28, true, 8), (31, true, 8), (32, true, 30), (33, true, 8), (35, true, 38), (36, true, 38), (37, true, 38), (38, true, 38), (39, true, 38), (40, true, 38), (41, true, 38), (42, true, 402), (43, true, 15), (45, true, 8), (47, true, 15), (48, true, 15), (49, true, 10), (51, true, 8), (52, true, 8), (55, true, 8), (56, true, 30), (57, true, 8), (59, true, 8), (60, true, 8), (61, true, 8), (63, true, 8), (64, true, 8), (66, true, 8), (69, true, 8), (70, true, 8), (71, true, 8), (73, true, 8), (75, true, 8), (76, true, 8), (77, true, 8), (79, true, 8), (80, true, 8), (81, true, 38), (82, true, 8), (84, true, 8), (85, true, 15), (86, true, 23), (87, true, 7), (88, true, 8), (89, true, 6), (90, true, 23), (91, true, 16), (92, true, 8), (93, true, 21), (94, true, 9), (96, true, 23), (97, true, 15), (98, true, 7), (99, true, 30), (100, true, 8), (101, true, 8), (104, true, 8), (105, true, 8), (106, true, 8), (108, true, 8), (109, true, 8), (111, true, 38), (114, true, 8), (115, true, 8), (116, true, 8), (117, true, 8), (119, true, 8), (121, true, 38), (122, true, 8), (123, true, 8), (124, true, 24), (126, true, 14), (128, true, 8), (129, true, 38), (130, true, 30), (131, true, 15), (134, true, 38), (135, true, 38), (136, true, 38), (137, true, 38), (138, true, 38), (139, true, 38), (140, true, 30), (141, true, 8), (142, true, 266), (143, false, 402), (146, false, 10), (147, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse89_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf179 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse89)
    (cert := [(0, true, 30), (1, true, 30), (4, true, 17), (5, true, 30), (6, true, 30), (7, true, 38), (8, true, 8), (10, true, 6), (11, true, 2), (12, true, 4), (13, true, 4), (14, true, 8), (15, true, 8), (16, true, 8), (18, true, 8), (19, true, 15), (20, true, 15), (21, true, 8), (22, true, 15), (23, true, 8), (25, true, 8), (26, true, 8), (27, true, 8), (28, true, 2), (29, true, 6), (30, true, 8), (32, true, 30), (34, true, 8), (35, true, 38), (36, true, 38), (37, true, 38), (38, true, 38), (39, true, 38), (40, true, 38), (41, true, 38), (42, true, 280), (43, true, 15), (44, true, 132), (46, true, 8), (47, true, 15), (48, true, 15), (50, true, 30), (51, true, 8), (53, true, 8), (54, true, 8), (57, true, 2), (58, true, 6), (59, true, 8), (60, true, 8), (61, true, 8), (62, true, 8), (65, true, 8), (67, true, 8), (68, true, 8), (70, true, 8), (71, true, 2), (72, true, 6), (74, true, 8), (75, true, 8), (76, true, 8), (78, true, 8), (79, true, 8), (80, true, 8), (81, true, 38), (83, true, 8), (84, true, 8), (85, true, 15), (86, true, 23), (87, true, 7), (88, true, 8), (89, true, 15), (90, true, 23), (91, true, 7), (92, true, 8), (93, true, 21), (95, true, 9), (96, true, 23), (97, true, 15), (98, true, 7), (99, true, 30), (100, true, 8), (102, true, 8), (103, true, 8), (105, true, 8), (107, true, 8), (108, true, 8), (110, true, 8), (112, true, 38), (113, true, 8), (115, true, 8), (116, true, 8), (118, true, 8), (120, true, 8), (121, true, 38), (122, true, 8), (123, true, 8), (125, true, 38), (127, true, 8), (129, true, 38), (130, true, 30), (131, true, 15), (132, true, 30), (133, true, 30), (134, true, 38), (135, true, 8), (136, true, 8), (137, true, 38), (138, true, 38), (139, true, 38), (140, true, 30), (141, true, 8), (142, true, 266), (143, false, 280), (144, false, 132), (146, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse89_subset r hr


end ProofLab.Erdos1011N41
