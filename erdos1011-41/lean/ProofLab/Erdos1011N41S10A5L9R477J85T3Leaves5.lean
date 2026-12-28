import ProofLab.Erdos1011N41S10A5L9R477J85T3Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t3_sparse5)
    (cert := [(0, true, 2), (3, true, 6), (4, true, 8), (9, true, 4), (10, true, 4), (11, true, 8), (13, true, 8), (14, true, 6), (15, true, 4), (17, true, 4), (19, true, 4), (21, true, 2), (24, true, 8), (25, true, 4), (26, true, 4), (28, true, 4), (31, true, 4), (33, true, 4), (37, true, 4), (38, true, 8), (41, true, 8), (42, true, 108), (45, true, 4), (47, true, 2), (48, true, 2), (49, true, 4), (50, true, 14), (53, true, 14), (57, true, 4), (61, true, 8), (62, true, 6), (63, true, 4), (64, true, 14), (68, true, 4), (70, true, 14), (73, true, 4), (74, true, 4), (75, true, 2), (76, true, 4), (77, true, 2), (78, true, 4), (79, true, 24), (82, true, 4), (86, true, 4), (90, true, 4), (94, true, 4), (95, true, 4), (98, true, 4), (99, true, 4), (100, true, 2), (101, true, 4), (104, true, 4), (106, true, 4), (107, true, 4), (109, true, 4), (111, true, 8), (113, true, 2), (117, true, 4), (118, true, 1), (119, true, 4), (120, true, 4), (122, true, 4), (124, true, 4), (125, true, 8), (126, true, 8), (127, false, 108)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l9_R477J85t3_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 5 71 21 0 477 85 3 ++ [⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l9_R477J85t3_sparse5)
    (cert := [(0, true, 275), (1, true, 22), (2, true, 77), (3, true, 104), (4, true, 44), (5, true, 99), (6, true, 187), (7, true, 66), (8, true, 66), (9, true, 99), (11, true, 275), (12, true, 187), (13, true, 253), (14, true, 253), (16, true, 22), (18, true, 127), (20, true, 22), (22, true, 275), (23, true, 231), (27, true, 22), (29, true, 22), (30, true, 127), (32, true, 22), (34, true, 22), (35, true, 22), (36, true, 62), (37, true, 65), (39, true, 22), (40, true, 22), (43, true, 253), (44, true, 2277), (46, true, 22), (47, true, 127), (51, true, 506), (52, true, 253), (54, true, 253), (55, true, 126), (56, true, 1), (58, true, 22), (59, true, 106), (60, true, 275), (62, true, 252), (65, true, 506), (66, true, 22), (67, true, 22), (69, true, 22), (71, true, 253), (72, true, 253), (73, true, 253), (74, true, 253), (76, true, 506), (80, true, 1012), (81, true, 22), (82, true, 126), (83, true, 1), (84, true, 22), (85, true, 22), (87, true, 22), (88, true, 22), (89, true, 22), (91, true, 22), (92, true, 22), (93, true, 22), (95, true, 127), (96, true, 22), (97, true, 107), (99, true, 253), (100, true, 148), (101, true, 125), (102, true, 22), (103, true, 22), (105, true, 22), (106, true, 127), (108, true, 127), (110, true, 210), (112, true, 275), (114, true, 148), (115, true, 22), (116, true, 22), (117, true, 127), (118, true, 126), (119, true, 275), (121, true, 275), (122, true, 253), (123, true, 22), (127, true, 253), (128, false, 2277)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l9_R477J85t3_sparse5_subset r hr


end ProofLab.Erdos1011N41
