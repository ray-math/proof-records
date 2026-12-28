import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse285

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf570 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse285)
    (cert := [(0, true, 258), (2, true, 66), (3, true, 246), (4, true, 258), (5, true, 240), (6, true, 246), (7, true, 1506), (8, true, 6), (11, true, 6), (12, true, 6), (13, true, 12), (14, true, 12), (15, true, 12), (16, true, 12), (17, true, 12), (18, true, 12), (19, true, 12), (20, true, 12), (21, true, 12), (22, true, 12), (23, true, 12), (24, true, 12), (25, true, 12), (26, true, 12), (27, true, 12), (28, true, 12), (29, true, 234), (30, true, 12), (31, true, 246), (32, true, 114), (33, true, 144), (35, true, 12), (36, true, 12), (37, true, 12), (38, true, 12), (39, true, 12), (40, true, 12), (41, true, 12), (42, true, 12), (43, true, 86), (45, true, 77), (46, true, 12), (47, true, 12), (48, true, 12), (49, true, 12), (50, true, 258), (51, true, 258), (52, true, 258), (53, true, 246), (54, true, 546), (55, true, 12), (56, true, 1260), (57, true, 1260), (60, true, 12), (61, true, 12), (62, true, 258), (63, true, 246), (64, true, 95), (65, true, 258), (67, true, 246), (69, true, 246), (70, true, 12), (72, true, 258), (73, true, 12), (74, true, 258), (75, true, 2778), (76, true, 12), (77, true, 163), (79, true, 12), (80, true, 246), (82, true, 24), (83, true, 222), (85, true, 258), (87, true, 12), (88, true, 12), (89, true, 12), (90, true, 12), (91, true, 12), (92, true, 12), (93, true, 12), (94, true, 12), (95, true, 80), (96, true, 83), (97, true, 12), (98, true, 12), (99, true, 12), (100, true, 12), (102, true, 234), (103, true, 246), (105, true, 492), (107, true, 234), (108, true, 12), (111, true, 504), (112, true, 258), (113, true, 12), (115, true, 163), (116, true, 12), (117, true, 12), (118, true, 12), (120, true, 163), (121, true, 12), (122, true, 12), (123, true, 12), (124, true, 80), (126, true, 83), (127, true, 163), (129, true, 12), (130, true, 40), (131, true, 83), (133, true, 258), (134, true, 192), (135, true, 258), (136, true, 258), (137, true, 258), (139, true, 12), (141, true, 792), (142, true, 774), (144, false, 1260), (145, true, 258), (146, true, 353), (147, false, 1260), (148, true, 258), (149, true, 3036)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse285_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf571 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse285)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (30, true, 1), (31, true, 1), (34, true, 1), (44, true, 2), (50, true, 2), (51, true, 2), (52, true, 12), (53, true, 2), (54, true, 2), (58, true, 2), (59, true, 2), (62, true, 2), (63, true, 1), (64, true, 2), (65, true, 12), (66, true, 1), (68, true, 1), (71, true, 10), (78, true, 2), (81, true, 1), (84, true, 1), (86, true, 1), (96, true, 2), (100, true, 2), (101, true, 1), (104, true, 2), (106, true, 1), (109, true, 1), (110, true, 2), (114, true, 2), (119, true, 2), (125, true, 2), (128, true, 2), (132, true, 1), (133, true, 2), (135, true, 2), (136, true, 2), (137, true, 2), (138, true, 2), (141, true, 4), (142, true, 16), (145, true, 2), (146, true, 14), (147, true, 4), (148, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse285_subset r hr


end ProofLab.Erdos1011N41
