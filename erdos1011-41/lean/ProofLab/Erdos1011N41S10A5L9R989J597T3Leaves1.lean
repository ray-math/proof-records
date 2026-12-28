import ProofLab.Erdos1011N41S10A5L9R989J597T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R989J597t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 989 597 3 ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 989 597 3 ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R989J597t3_sparse1)
    (cert := [(0, true, 8), (1, true, 4), (2, true, 4), (7, true, 12), (9, true, 8), (11, true, 12), (12, true, 8), (13, true, 1), (14, true, 8), (15, true, 6), (16, true, 2), (17, true, 5), (18, true, 5), (19, true, 7), (20, true, 1), (21, true, 7), (23, true, 5), (24, true, 2), (25, true, 2), (26, true, 5), (28, true, 2), (29, true, 6), (30, true, 5), (31, true, 4), (32, true, 2), (33, true, 2), (36, true, 2), (37, true, 10), (38, true, 5), (39, true, 2), (40, true, 5), (41, true, 5), (42, true, 5), (43, true, 5), (44, true, 2), (45, true, 10), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 8), (52, true, 8), (55, true, 10), (58, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (68, true, 2), (69, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (76, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (84, true, 2), (86, true, 2), (87, true, 2), (89, true, 2), (90, true, 2), (91, true, 2), (92, true, 2), (93, true, 5), (94, true, 8), (95, true, 2), (96, true, 12), (97, true, 12), (98, true, 12), (99, true, 12), (100, true, 12), (101, true, 8), (102, true, 2), (103, true, 2), (126, false, 8), (127, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R989J597t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R989J597t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 989 597 3 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 989 597 3 ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R989J597t3_sparse1)
    (cert := [(0, true, 6), (1, true, 1), (3, true, 3), (4, true, 3), (5, true, 5), (6, true, 5), (7, true, 2), (8, true, 1), (9, true, 5), (10, true, 1), (12, true, 5), (14, true, 6), (15, true, 5), (16, true, 1), (17, true, 3), (18, true, 3), (19, true, 4), (20, true, 1), (21, true, 4), (22, true, 1), (23, true, 3), (24, true, 1), (26, true, 3), (27, true, 1), (29, true, 3), (30, true, 3), (31, true, 3), (32, true, 1), (34, true, 1), (35, true, 1), (37, true, 6), (38, true, 3), (40, true, 3), (41, true, 3), (42, true, 3), (43, true, 3), (44, true, 1), (45, true, 6), (51, true, 5), (53, true, 1), (54, true, 1), (56, true, 1), (57, true, 5), (59, true, 1), (61, true, 1), (64, true, 1), (65, true, 1), (67, true, 1), (68, true, 1), (70, true, 1), (71, true, 1), (73, true, 1), (75, true, 1), (77, true, 1), (81, true, 1), (83, true, 1), (84, true, 1), (85, true, 1), (88, true, 1), (90, true, 1), (93, true, 3), (94, true, 7), (96, true, 6), (98, true, 7), (99, true, 7), (100, true, 6), (101, true, 5), (104, true, 1), (105, true, 1), (106, true, 1), (107, true, 1), (108, true, 1), (109, true, 1), (110, true, 1), (111, true, 1), (112, true, 1), (113, true, 1), (114, true, 1), (115, true, 1), (116, true, 1), (117, true, 1), (118, true, 1), (119, true, 1), (120, true, 1), (121, true, 1), (122, true, 1), (123, true, 1), (124, true, 1), (125, true, 1), (126, true, 5)])
    (bcert := [(1126, false, 1), (1134, false, 1), (1142, false, 1), (1190, false, 1), (1198, false, 1), (1254, false, 1), (1262, false, 1), (1382, false, 1), (1390, false, 1), (1446, false, 1), (1454, false, 1), (1638, false, 1), (1646, false, 1), (1654, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l9_R989J597t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
