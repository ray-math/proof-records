import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse265

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf530 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse265)
    (cert := [(0, true, 170), (1, true, 22), (2, true, 22), (3, true, 22), (5, true, 22), (6, true, 22), (8, true, 18), (11, true, 4), (13, true, 4), (17, true, 11), (18, true, 11), (21, true, 11), (22, true, 4), (23, true, 2), (26, true, 2), (27, true, 4), (29, true, 4), (30, true, 8), (31, true, 18), (32, true, 170), (33, true, 148), (37, true, 22), (38, true, 22), (39, true, 11), (41, true, 22), (42, true, 11), (43, true, 22), (44, true, 4), (46, true, 22), (49, true, 11), (51, true, 22), (52, true, 170), (53, true, 11), (54, true, 11), (55, true, 22), (57, true, 4), (59, true, 4), (61, true, 4), (63, true, 4), (65, true, 26), (67, true, 11), (69, true, 11), (72, true, 11), (74, true, 4), (75, true, 4), (77, true, 4), (79, true, 4), (81, true, 26), (83, true, 22), (85, true, 11), (87, true, 4), (88, true, 11), (89, true, 11), (91, true, 11), (93, true, 22), (96, true, 11), (99, true, 4), (101, true, 4), (103, true, 26), (105, true, 4), (107, true, 4), (109, true, 26), (111, true, 4), (113, true, 26), (115, true, 22), (116, true, 4), (120, true, 4), (121, true, 7), (122, true, 170), (123, true, 22), (124, true, 170), (125, true, 22), (126, true, 22), (127, true, 170), (128, true, 44), (129, false, 148), (131, true, 11), (132, true, 22), (133, true, 22), (135, true, 55), (136, true, 192)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse265_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf531 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse265)
    (cert := [(0, true, 52), (1, true, 52), (2, true, 52), (3, true, 52), (4, true, 52), (5, true, 52), (6, true, 52), (7, true, 52), (9, true, 52), (10, true, 52), (12, true, 34), (14, true, 14), (15, true, 20), (16, true, 26), (17, true, 26), (19, true, 52), (20, true, 52), (22, true, 34), (24, true, 18), (25, true, 16), (27, true, 34), (28, true, 2), (29, true, 32), (30, true, 86), (34, true, 286), (35, true, 52), (36, true, 52), (37, true, 52), (38, true, 52), (40, true, 926), (45, true, 34), (47, true, 234), (48, true, 26), (50, true, 26), (53, true, 52), (56, true, 16), (58, true, 18), (60, true, 34), (62, true, 34), (64, true, 34), (66, true, 86), (67, true, 26), (68, true, 26), (70, true, 52), (71, true, 26), (73, true, 34), (76, true, 34), (78, true, 34), (80, true, 34), (82, true, 86), (84, true, 104), (86, true, 34), (90, true, 104), (92, true, 52), (94, true, 26), (95, true, 78), (97, true, 52), (98, true, 34), (100, true, 34), (102, true, 48), (104, true, 38), (106, true, 34), (108, true, 34), (110, true, 86), (112, true, 34), (114, true, 86), (117, true, 86), (118, true, 17), (119, true, 9), (122, true, 52), (123, true, 52), (124, true, 52), (125, true, 52), (126, true, 52), (128, true, 104), (129, true, 390), (130, false, 926), (131, false, 52), (133, false, 78), (134, false, 234)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse265_subset r hr


end ProofLab.Erdos1011N41
