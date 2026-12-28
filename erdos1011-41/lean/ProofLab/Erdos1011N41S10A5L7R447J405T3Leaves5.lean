import ProofLab.Erdos1011N41S10A5L7R447J405T3Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R447J405t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 3 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 3 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R447J405t3_sparse5)
    (cert := [(0, true, 4788), (1, true, 4788), (2, true, 72), (3, true, 3924), (4, true, 4788), (5, true, 2286), (6, true, 3996), (7, true, 3978), (8, true, 1989), (9, true, 1476), (10, true, 738), (11, true, 792), (12, true, 1989), (13, true, 1989), (14, true, 18), (15, true, 792), (16, true, 792), (17, true, 792), (18, true, 792), (19, true, 18), (20, true, 18), (21, true, 18), (22, true, 18), (23, true, 792), (24, true, 792), (25, true, 792), (26, true, 630), (27, true, 162), (28, true, 18), (29, true, 18), (30, true, 18), (31, true, 18), (32, true, 1547), (34, true, 792), (37, true, 792), (38, true, 378), (39, true, 414), (40, true, 504), (41, true, 288), (42, true, 18), (43, true, 145), (44, true, 2502), (45, true, 3240), (46, true, 18), (47, true, 18), (48, true, 18), (49, true, 1547), (50, true, 3978), (51, true, 1989), (52, true, 1989), (53, true, 18), (54, true, 18), (55, true, 1989), (56, true, 810), (57, true, 810), (58, true, 810), (59, true, 810), (60, true, 2781), (61, true, 3186), (62, true, 2781), (63, true, 2781), (64, true, 405), (65, true, 2781), (66, true, 1197), (67, true, 18), (68, true, 18), (69, true, 18), (70, true, 18), (71, true, 18), (72, true, 18), (73, true, 1547), (74, true, 810), (75, true, 810), (76, true, 810), (77, true, 810), (78, true, 738), (79, true, 72), (80, true, 810), (81, true, 810), (82, true, 810), (83, true, 18), (84, true, 18), (85, true, 18), (86, true, 18), (87, true, 1547), (88, true, 18), (89, true, 18), (90, true, 18), (91, true, 18), (92, true, 18), (93, true, 1547), (94, true, 810), (95, true, 810), (96, true, 810), (97, true, 810), (98, true, 810), (99, true, 810), (100, true, 324), (101, true, 486), (102, true, 810), (103, true, 18), (104, true, 18), (105, true, 18), (106, true, 18), (107, true, 1105), (108, true, 442), (109, true, 18), (110, true, 1547), (111, true, 18), (112, true, 18), (113, true, 18), (114, true, 1547), (115, true, 18), (116, true, 1547), (117, true, 810), (118, true, 810), (119, true, 810), (120, true, 810), (121, true, 810), (122, true, 18), (123, true, 1326), (124, true, 221), (125, true, 18), (126, true, 663), (127, true, 884), (128, true, 1547), (129, true, 442), (130, true, 3241), (131, true, 4788), (132, true, 4788), (133, true, 4788), (134, true, 4788), (135, true, 4788), (136, true, 4788), (137, true, 4788), (138, true, 3978), (139, true, 18), (140, true, 792), (145, true, 5887), (146, true, 3978)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R447J405t3_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 3 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 3 ++ [⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(520, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R447J405t3_sparse5)
    (cert := [(33, true, 1), (35, true, 1), (36, true, 1), (137, true, 1), (141, false, 1), (142, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R447J405t3_sparse5_subset r hr


end ProofLab.Erdos1011N41
