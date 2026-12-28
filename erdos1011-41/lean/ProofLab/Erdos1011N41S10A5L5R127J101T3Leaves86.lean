import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse86

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf172 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse86)
    (cert := [(2, true, 18), (3, true, 18), (6, true, 9), (7, true, 18), (8, true, 18), (9, true, 18), (10, true, 8), (11, true, 18), (12, true, 18), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 7), (20, true, 12), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 19), (26, true, 9), (28, true, 1), (29, true, 9), (31, true, 9), (32, true, 1), (33, true, 1), (34, true, 4), (35, true, 15), (36, true, 1), (37, true, 1), (38, true, 19), (39, true, 1), (40, true, 19), (41, true, 19), (42, true, 18), (43, true, 141), (45, true, 18), (46, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 19), (54, true, 9), (55, true, 1), (56, true, 8), (57, true, 1), (58, true, 9), (59, true, 1), (60, true, 1), (62, true, 19), (63, true, 1), (64, true, 1), (65, true, 19), (67, true, 1), (68, true, 3), (69, true, 16), (70, true, 19), (73, true, 9), (74, true, 1), (75, true, 9), (77, true, 9), (78, true, 1), (79, true, 1), (82, true, 19), (83, true, 1), (84, true, 1), (85, true, 19), (86, true, 1), (87, true, 19), (88, true, 19), (89, true, 1), (90, true, 9), (92, true, 9), (93, true, 9), (94, true, 1), (97, true, 19), (98, true, 1), (99, true, 18), (101, true, 8), (102, true, 9), (103, true, 18), (105, true, 1), (106, true, 4), (107, true, 15), (109, true, 19), (110, true, 1), (111, true, 19), (112, true, 19), (113, true, 19), (114, true, 1), (115, true, 8), (118, true, 18), (119, true, 18), (120, true, 17), (121, true, 18), (122, true, 18), (123, false, 200), (125, true, 18), (126, true, 18), (128, true, 18), (129, true, 18), (130, true, 18), (131, true, 18), (132, false, 141)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse86_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf173 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse86)
    (cert := [(0, true, 14), (1, true, 14), (4, true, 14), (5, true, 14), (8, true, 14), (11, true, 14), (12, true, 14), (13, true, 14), (19, true, 6), (20, true, 2), (25, true, 8), (27, true, 7), (29, true, 7), (30, true, 7), (35, true, 8), (38, true, 8), (40, true, 8), (41, true, 8), (42, true, 14), (44, true, 14), (45, true, 14), (47, true, 32), (52, true, 8), (53, true, 7), (56, true, 7), (58, true, 7), (61, true, 8), (66, true, 8), (69, true, 8), (71, true, 8), (72, true, 7), (75, true, 7), (76, true, 7), (80, true, 6), (81, true, 2), (85, true, 8), (87, true, 8), (88, true, 8), (90, true, 7), (91, true, 7), (92, true, 7), (95, true, 4), (96, true, 4), (99, true, 14), (100, true, 7), (103, true, 7), (104, true, 14), (107, true, 8), (108, true, 8), (111, true, 8), (112, true, 8), (113, true, 8), (115, true, 1), (116, true, 6), (117, true, 14), (118, true, 14), (120, true, 14), (121, true, 14), (122, true, 14), (123, false, 94), (125, true, 14), (126, true, 14), (128, true, 14), (129, true, 14), (130, true, 14), (131, true, 14), (132, true, 14), (133, false, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse86_subset r hr


end ProofLab.Erdos1011N41
