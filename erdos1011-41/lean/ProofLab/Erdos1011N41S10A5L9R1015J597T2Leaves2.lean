import ProofLab.Erdos1011N41S10A5L9R1015J597T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R1015J597t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 1015 597 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 1015 597 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R1015J597t2_sparse2)
    (cert := [(0, true, 136), (2, true, 136), (3, true, 60), (4, true, 46), (5, true, 128), (7, true, 72), (8, true, 72), (9, true, 22), (10, true, 86), (11, true, 86), (13, true, 86), (14, true, 8), (16, true, 8), (17, true, 8), (18, true, 86), (19, true, 48), (21, true, 6), (22, true, 80), (23, true, 64), (24, true, 56), (25, true, 48), (26, true, 44), (27, true, 4), (28, true, 48), (29, true, 4), (30, true, 2), (31, true, 80), (32, true, 16), (33, true, 16), (34, true, 16), (35, true, 36), (36, true, 42), (38, true, 8), (39, true, 86), (40, true, 86), (43, true, 16), (44, true, 20), (45, true, 4), (46, true, 86), (47, true, 34), (48, true, 26), (49, true, 26), (50, true, 8), (51, true, 16), (52, true, 16), (54, true, 16), (56, true, 8), (57, true, 8), (58, true, 8), (60, true, 8), (61, true, 8), (63, true, 8), (64, true, 8), (66, true, 8), (68, true, 8), (69, true, 8), (71, true, 8), (72, true, 8), (73, true, 86), (75, true, 776), (77, true, 8), (79, true, 56), (80, true, 8), (81, true, 8), (83, true, 48), (85, true, 56), (87, true, 56), (88, true, 8), (89, true, 8), (91, true, 64), (92, true, 8), (93, true, 8), (95, true, 48), (97, true, 56), (99, true, 56), (101, true, 56), (103, true, 56), (105, true, 48), (107, true, 56), (109, true, 56), (110, true, 8), (111, true, 16), (113, true, 16), (115, true, 16), (116, true, 16), (117, true, 16), (118, true, 24), (119, true, 16), (122, true, 16), (123, true, 8), (125, true, 16), (128, true, 16), (131, true, 16), (132, true, 43), (133, true, 136), (134, true, 42), (135, true, 128), (136, true, 128), (137, true, 128), (138, true, 128), (139, true, 136), (140, true, 64), (141, true, 8), (142, true, 48), (143, true, 8), (145, true, 8), (146, true, 64), (147, false, 776)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R1015J597t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R1015J597t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 1015 597 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 1015 597 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R1015J597t2_sparse2)
    (cert := [(0, true, 832), (1, true, 418), (2, true, 832), (3, true, 288), (4, true, 242), (5, true, 832), (6, true, 538), (7, true, 352), (9, true, 54), (10, true, 406), (11, true, 406), (12, true, 184), (13, true, 406), (15, true, 8), (18, true, 406), (20, true, 248), (22, true, 406), (23, true, 352), (24, true, 256), (25, true, 64), (27, true, 64), (28, true, 64), (30, true, 178), (31, true, 228), (32, true, 104), (33, true, 104), (34, true, 40), (36, true, 234), (37, true, 170), (38, true, 2), (39, true, 406), (40, true, 212), (41, true, 194), (42, true, 96), (43, true, 128), (44, true, 352), (45, true, 64), (46, true, 406), (47, true, 396), (49, true, 10), (50, true, 224), (51, true, 232), (52, true, 120), (53, true, 112), (54, true, 224), (55, true, 3328), (57, true, 8), (59, true, 2208), (62, true, 192), (65, true, 184), (67, true, 184), (68, true, 192), (70, true, 8), (74, true, 406), (76, true, 352), (78, true, 256), (82, true, 248), (84, true, 248), (86, true, 256), (90, true, 256), (94, true, 64), (96, true, 64), (98, true, 256), (100, true, 64), (102, true, 64), (104, true, 248), (106, true, 248), (108, true, 256), (110, true, 224), (112, true, 232), (113, true, 232), (114, true, 224), (116, true, 416), (117, true, 416), (118, true, 416), (120, true, 416), (121, true, 416), (124, true, 224), (125, true, 8), (126, true, 104), (127, true, 120), (129, true, 232), (130, true, 224), (132, true, 203), (133, true, 832), (134, true, 832), (135, true, 832), (136, true, 426), (137, true, 832), (138, true, 832), (139, true, 832), (140, true, 352), (141, true, 224), (142, true, 64), (144, true, 184), (145, true, 8), (146, true, 352), (147, true, 352), (148, false, 3328), (149, false, 2208)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R1015J597t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
