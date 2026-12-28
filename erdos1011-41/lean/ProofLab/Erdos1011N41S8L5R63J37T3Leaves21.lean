import ProofLab.Erdos1011N41S8L5R63J37T3Sparse21

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse21)
    (cert := [(0, true, 50), (1, true, 100), (2, true, 10), (3, true, 62), (5, true, 26), (6, true, 38), (7, true, 2), (10, true, 8), (11, true, 28), (13, true, 6), (14, true, 6), (15, true, 6), (17, true, 26), (18, true, 26), (19, true, 26), (20, true, 26), (21, true, 44), (22, true, 8), (23, true, 4), (25, true, 16), (27, true, 4), (29, true, 158), (30, true, 6), (32, true, 12), (33, true, 6), (34, true, 12), (36, true, 94), (37, true, 56), (38, true, 12), (40, true, 396), (43, true, 8), (44, true, 12), (45, true, 4), (47, true, 38), (48, true, 12), (50, true, 20), (51, true, 12), (53, true, 16), (55, true, 28), (57, true, 16), (58, true, 62), (59, true, 32), (60, true, 38), (63, true, 32), (64, true, 12), (65, true, 12), (67, true, 32), (69, true, 12), (71, true, 12), (74, true, 34), (75, true, 12), (77, true, 30), (79, true, 64), (80, true, 12), (83, true, 26), (84, true, 12), (86, true, 16), (88, true, 28), (90, true, 22), (91, true, 6), (92, true, 7), (93, true, 54), (94, true, 58), (95, true, 26), (97, true, 12), (98, true, 8), (99, true, 4), (100, true, 16), (101, true, 4), (102, true, 12), (103, true, 12), (104, true, 12), (105, true, 8), (106, true, 12), (107, true, 4), (108, true, 12), (109, true, 12), (110, true, 20), (111, true, 12), (112, true, 16), (113, true, 28), (114, true, 16), (115, true, 12), (116, true, 12), (117, true, 12), (118, true, 8), (119, true, 12), (120, true, 4), (121, true, 12), (122, true, 12), (123, true, 20), (124, true, 12), (125, true, 16), (126, true, 28), (127, true, 16), (128, true, 12), (129, true, 12), (130, true, 12), (131, true, 4), (132, true, 8), (133, true, 62), (135, false, 158), (136, false, 56), (137, true, 52), (138, false, 396), (139, true, 70), (140, true, 88)])
    (bcert := [(1188, false, 12), (1189, false, 12), (1190, false, 12), (1192, false, 12), (1196, false, 12), (1198, false, 12), (1204, false, 12), (1206, false, 12), (1220, false, 12), (1221, false, 4), (1224, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse21_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse21)
    (cert := [(0, true, 14), (3, true, 19), (4, true, 15), (5, true, 5), (6, true, 13), (8, true, 8), (9, true, 13), (10, true, 5), (11, true, 3), (12, true, 3), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 1), (17, true, 8), (18, true, 8), (19, true, 8), (24, true, 1), (26, true, 1), (28, true, 1), (29, true, 26), (30, true, 4), (31, true, 62), (32, true, 5), (33, true, 4), (35, true, 77), (39, true, 6), (41, true, 8), (42, true, 5), (46, true, 13), (49, true, 5), (52, true, 6), (54, true, 6), (56, true, 6), (58, true, 19), (59, true, 12), (61, true, 13), (62, true, 10), (63, true, 2), (65, true, 3), (66, true, 5), (68, true, 12), (70, true, 8), (72, true, 6), (73, true, 13), (76, true, 8), (78, true, 21), (81, true, 3), (82, true, 6), (85, true, 6), (87, true, 6), (89, true, 10), (91, true, 4), (93, true, 14), (94, true, 19), (95, true, 8), (96, true, 1), (97, true, 5), (102, true, 5), (104, true, 5), (105, true, 5), (108, true, 5), (110, true, 5), (112, true, 5), (113, true, 5), (114, true, 5), (115, true, 5), (117, true, 5), (118, true, 5), (121, true, 5), (123, true, 5), (125, true, 5), (126, true, 5), (127, true, 5), (128, true, 5), (129, true, 5), (132, true, 5), (133, true, 19), (135, false, 26), (137, true, 16), (138, true, 8), (139, false, 62), (140, false, 81)])
    (bcert := [(1188, false, 5), (1189, false, 5), (1190, false, 5), (1192, false, 5), (1196, false, 5), (1197, false, 5), (1198, false, 5), (1204, false, 5), (1206, false, 5), (1220, false, 5), (1222, false, 5), (1224, false, 5), (1228, false, 5), (1230, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse21_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
