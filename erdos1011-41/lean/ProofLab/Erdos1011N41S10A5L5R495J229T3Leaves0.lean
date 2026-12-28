import ProofLab.Erdos1011N41S10A5L5R495J229T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R495J229t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 495 229 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 495 229 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R495J229t3_sparse0)
    (cert := [(0, true, 306), (1, true, 156), (3, true, 140), (5, true, 280), (6, true, 150), (7, true, 150), (8, true, 202), (9, true, 280), (10, true, 280), (12, true, 202), (13, true, 228), (14, true, 186), (16, true, 46), (17, true, 7), (18, true, 140), (19, true, 26), (20, true, 26), (21, true, 26), (22, true, 26), (23, true, 26), (24, true, 26), (25, true, 224), (26, true, 26), (27, true, 78), (28, true, 52), (29, true, 94), (30, true, 26), (31, true, 140), (32, true, 26), (34, true, 26), (35, true, 26), (36, true, 26), (37, true, 26), (38, true, 26), (39, true, 26), (40, true, 26), (41, true, 26), (42, true, 26), (44, true, 26), (45, true, 26), (46, true, 26), (48, true, 26), (49, true, 26), (51, true, 26), (52, true, 26), (53, true, 26), (54, true, 7), (55, true, 19), (56, true, 756), (58, true, 140), (59, true, 140), (60, true, 26), (61, true, 166), (62, true, 166), (63, true, 88), (64, true, 26), (65, true, 26), (66, true, 26), (67, true, 26), (68, true, 26), (69, true, 26), (70, true, 224), (73, true, 26), (75, true, 26), (76, true, 26), (77, true, 224), (78, true, 26), (79, true, 10), (80, true, 16), (81, true, 26), (82, true, 224), (84, true, 26), (85, true, 26), (86, true, 26), (87, true, 112), (88, true, 56), (89, true, 56), (90, true, 224), (92, true, 26), (93, true, 26), (94, true, 26), (95, true, 168), (96, true, 56), (97, true, 224), (100, true, 224), (102, true, 26), (103, true, 224), (104, true, 140), (105, true, 26), (106, true, 36), (107, true, 218), (108, true, 166), (109, true, 150), (110, true, 130), (111, true, 26), (113, true, 26), (114, true, 26), (115, true, 26), (116, true, 20), (117, true, 6), (118, true, 26), (119, true, 26), (120, true, 26), (122, true, 26), (123, true, 26), (125, true, 26), (126, true, 26), (127, true, 84), (128, true, 56), (130, true, 306), (131, true, 306), (132, true, 306), (133, true, 156), (134, true, 156), (135, true, 104), (136, true, 306), (137, true, 36), (138, true, 299), (139, true, 280), (140, true, 26), (141, false, 756)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R495J229t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R495J229t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 495 229 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 495 229 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R495J229t3_sparse0)
    (cert := [(0, true, 16), (1, true, 12), (2, true, 22), (4, true, 4), (5, true, 36), (6, true, 26), (7, true, 26), (8, true, 30), (9, true, 36), (10, true, 36), (11, true, 18), (12, true, 32), (13, true, 32), (14, true, 30), (15, true, 5), (16, true, 17), (17, true, 7), (18, true, 18), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 14), (26, true, 2), (27, true, 4), (28, true, 4), (29, true, 6), (30, true, 2), (31, true, 18), (32, true, 2), (33, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (49, true, 2), (50, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (57, true, 36), (58, true, 18), (59, true, 18), (60, true, 2), (61, true, 20), (62, true, 20), (63, true, 14), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (69, true, 2), (71, true, 8), (72, true, 6), (73, true, 2), (74, true, 2), (76, true, 2), (77, true, 14), (78, true, 2), (79, true, 2), (81, true, 2), (83, true, 14), (84, true, 2), (85, true, 2), (86, true, 2), (89, true, 14), (91, true, 14), (92, true, 2), (93, true, 2), (94, true, 2), (95, true, 14), (98, true, 14), (99, true, 4), (100, true, 2), (101, true, 8), (102, true, 2), (103, true, 14), (104, true, 18), (105, true, 2), (106, true, 10), (107, true, 24), (108, true, 20), (109, true, 26), (110, true, 10), (111, true, 2), (112, true, 2), (114, true, 2), (115, true, 2), (116, true, 2), (118, true, 2), (119, true, 2), (120, true, 2), (121, true, 2), (123, true, 2), (124, true, 2), (126, true, 2), (128, true, 14), (129, true, 4), (130, true, 38), (131, true, 38), (132, true, 34), (133, true, 12), (134, true, 12), (135, true, 8), (136, true, 33), (137, true, 7), (138, true, 31), (139, true, 36), (140, true, 2), (141, true, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R495J229t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
