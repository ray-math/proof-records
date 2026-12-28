import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse86

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf172 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse86)
    (cert := [(0, true, 90), (5, true, 90), (6, true, 90), (7, true, 90), (8, true, 90), (9, true, 90), (10, true, 18), (11, true, 72), (15, true, 90), (16, true, 90), (17, true, 9), (19, true, 18), (21, true, 18), (25, true, 90), (26, true, 72), (27, true, 18), (30, true, 90), (31, true, 18), (34, true, 18), (36, true, 18), (39, true, 18), (41, true, 99), (42, true, 99), (43, true, 99), (44, true, 99), (45, true, 99), (46, true, 99), (47, true, 90), (48, true, 90), (49, true, 630), (54, true, 18), (56, true, 86), (57, true, 4), (60, true, 90), (64, true, 90), (65, true, 18), (67, true, 18), (69, true, 18), (71, true, 18), (74, true, 90), (77, true, 90), (79, true, 90), (80, true, 18), (82, true, 18), (84, true, 18), (86, true, 18), (88, true, 8), (89, true, 4), (90, true, 103), (92, true, 65), (93, true, 18), (96, true, 180), (98, true, 90), (99, true, 103), (100, true, 13), (101, true, 13), (102, true, 13), (103, true, 38), (104, true, 4), (105, true, 94), (107, true, 18), (109, true, 18), (111, true, 18), (113, true, 18), (115, true, 9), (116, true, 9), (118, true, 18), (119, true, 27), (120, true, 90), (121, true, 90), (124, true, 99), (125, true, 90), (126, false, 90), (127, true, 90), (128, false, 630), (129, true, 594)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse86_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf173 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse86)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 52), (6, true, 40), (9, true, 12), (12, true, 12), (13, true, 12), (14, true, 6), (18, true, 6), (19, true, 12), (20, true, 4), (22, true, 4), (23, true, 12), (24, true, 18), (26, true, 6), (28, true, 12), (29, true, 6), (30, true, 12), (32, true, 4), (33, true, 12), (34, true, 12), (35, true, 4), (37, true, 8), (38, true, 8), (39, true, 4), (40, true, 12), (47, true, 56), (48, true, 12), (50, true, 52), (51, true, 66), (52, true, 68), (53, true, 132), (55, true, 16), (58, true, 18), (59, true, 4), (61, true, 14), (62, true, 40), (63, true, 18), (66, true, 16), (68, true, 16), (70, true, 16), (72, true, 16), (73, true, 12), (75, true, 6), (76, true, 12), (78, true, 6), (79, true, 18), (81, true, 16), (83, true, 16), (85, true, 16), (87, true, 16), (88, true, 16), (91, true, 20), (94, true, 16), (95, true, 36), (97, true, 18), (101, true, 36), (105, true, 12), (106, true, 6), (108, true, 16), (110, true, 16), (112, true, 16), (114, true, 16), (116, true, 16), (117, true, 7), (118, true, 2), (122, true, 12), (123, true, 12), (124, true, 12), (125, true, 12), (126, false, 56), (127, true, 12), (128, true, 52), (129, false, 66), (130, false, 40), (132, false, 68), (133, false, 132)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse86_subset r hr


end ProofLab.Erdos1011N41
