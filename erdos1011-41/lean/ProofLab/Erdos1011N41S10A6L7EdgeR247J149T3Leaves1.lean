import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse1)
    (cert := [(0, true, 166), (2, true, 570), (3, true, 130), (4, true, 130), (6, true, 28), (7, true, 138), (8, true, 166), (9, true, 166), (11, true, 130), (12, true, 130), (14, true, 166), (15, true, 490), (16, true, 166), (17, true, 6), (18, true, 30), (19, true, 36), (20, true, 36), (21, true, 52), (22, true, 36), (23, true, 14), (24, true, 22), (25, true, 28), (26, true, 8), (27, true, 36), (28, true, 36), (29, true, 65), (30, true, 36), (31, true, 52), (32, true, 36), (33, true, 36), (34, true, 36), (35, true, 65), (37, true, 36), (38, true, 65), (40, true, 36), (41, true, 52), (43, true, 52), (45, true, 52), (46, true, 36), (47, true, 52), (48, true, 26), (49, true, 26), (50, true, 130), (51, true, 36), (52, true, 36), (53, true, 36), (54, true, 36), (55, true, 36), (56, true, 2510), (57, true, 352), (58, true, 65), (59, true, 36), (60, true, 52), (62, true, 36), (63, true, 36), (64, true, 36), (65, true, 65), (66, true, 36), (67, true, 484), (68, true, 376), (69, true, 65), (71, true, 36), (72, true, 324), (74, true, 52), (75, true, 150), (76, true, 166), (77, true, 52), (78, true, 52), (79, true, 36), (80, true, 52), (81, true, 182), (83, true, 36), (84, true, 36), (85, true, 36), (86, true, 36), (87, true, 36), (88, true, 65), (90, true, 52), (91, true, 52), (93, true, 195), (95, true, 52), (96, true, 36), (97, true, 52), (98, true, 182), (99, true, 65), (100, true, 36), (101, true, 36), (102, true, 36), (103, true, 65), (104, true, 65), (105, true, 65), (106, true, 36), (107, true, 65), (108, true, 36), (109, true, 101), (110, true, 58), (111, true, 30), (112, true, 6), (113, true, 52), (114, true, 52), (115, true, 182), (117, true, 16), (118, true, 36), (120, true, 182), (122, true, 52), (123, true, 182), (125, true, 36), (126, true, 182), (127, true, 312), (128, true, 36), (129, true, 36), (130, true, 36), (131, true, 36), (132, true, 36), (133, true, 52), (134, true, 13), (135, true, 166), (136, true, 130), (137, true, 130), (138, true, 78), (139, true, 130), (140, true, 36), (142, false, 2510), (143, false, 376), (144, false, 352), (145, false, 324), (146, true, 484), (147, true, 316)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 3 ++ [⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse1)
    (cert := [(0, true, 10), (1, true, 10), (4, true, 10), (5, true, 10), (9, true, 10), (10, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (21, true, 4), (29, true, 5), (31, true, 4), (36, true, 5), (39, true, 5), (41, true, 2), (42, true, 2), (44, true, 4), (45, true, 4), (47, true, 4), (48, true, 4), (50, true, 10), (56, true, 66), (57, true, 48), (58, true, 5), (61, true, 4), (65, true, 5), (70, true, 5), (73, true, 10), (74, true, 4), (77, true, 4), (78, true, 4), (80, true, 4), (82, true, 14), (89, true, 5), (90, true, 4), (91, true, 4), (92, true, 5), (94, true, 10), (95, true, 4), (97, true, 4), (98, true, 14), (99, true, 5), (103, true, 10), (105, true, 5), (107, true, 5), (108, true, 10), (110, true, 5), (113, true, 4), (114, true, 4), (116, true, 14), (117, true, 4), (119, true, 10), (120, true, 2), (121, true, 2), (122, true, 4), (123, true, 8), (124, true, 6), (126, true, 14), (127, true, 24), (133, true, 4), (134, true, 1), (135, true, 10), (136, true, 10), (137, true, 10), (138, true, 6), (139, true, 10), (142, false, 66), (144, false, 48), (145, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l7edge_R247J149t3_sparse1_subset r hr


end ProofLab.Erdos1011N41
