import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse363

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf726 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(38, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(38, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse363)
    (cert := [(0, true, 126), (1, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (7, true, 126), (8, true, 126), (9, true, 126), (15, true, 48), (21, true, 48), (22, true, 126), (24, true, 126), (25, true, 84), (26, true, 14), (27, true, 28), (30, true, 48), (35, true, 48), (37, true, 42), (39, true, 6), (41, true, 48), (48, true, 48), (49, true, 14), (50, true, 14), (51, true, 98), (53, true, 126), (55, true, 126), (58, true, 30), (60, true, 18), (64, true, 48), (67, true, 18), (68, true, 30), (70, true, 42), (71, true, 6), (73, true, 126), (75, true, 126), (77, true, 126), (81, true, 48), (85, true, 48), (88, true, 48), (90, true, 48), (92, true, 140), (94, true, 112), (96, true, 48), (97, true, 252), (99, true, 126), (100, true, 56), (101, true, 14), (103, true, 42), (104, true, 140), (105, true, 14), (106, true, 140), (108, true, 36), (109, true, 12), (112, true, 30), (113, true, 18), (116, true, 48), (118, true, 24), (119, true, 24), (121, true, 48), (122, true, 48), (123, true, 15), (126, true, 126), (128, true, 126), (129, true, 126), (130, true, 126), (131, true, 126), (141, true, 126), (142, true, 126), (143, true, 126), (144, false, 630)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse363_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf727 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(38, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(1272, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(38, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(1272, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse363)
    (cert := [(0, true, 38), (2, true, 38), (4, true, 38), (5, true, 38), (6, true, 38), (7, true, 38), (8, true, 38), (9, true, 38), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 44), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 6), (20, true, 24), (21, true, 20), (22, true, 19), (23, true, 6), (24, true, 19), (25, true, 19), (28, true, 6), (29, true, 6), (30, true, 44), (31, true, 6), (32, true, 6), (33, true, 26), (34, true, 8), (35, true, 10), (36, true, 6), (38, true, 44), (40, true, 44), (42, true, 324), (43, true, 6), (44, true, 6), (45, true, 6), (46, true, 6), (47, true, 44), (49, true, 19), (52, true, 6), (53, true, 19), (54, true, 19), (56, true, 6), (57, true, 6), (59, true, 44), (61, true, 6), (62, true, 4), (63, true, 2), (65, true, 44), (66, true, 6), (68, true, 44), (69, true, 44), (72, true, 19), (74, true, 6), (76, true, 19), (78, true, 19), (79, true, 6), (80, true, 6), (81, true, 44), (82, true, 6), (83, true, 6), (84, true, 44), (86, true, 6), (87, true, 44), (89, true, 20), (90, true, 24), (91, true, 6), (92, true, 19), (93, true, 38), (95, true, 6), (96, true, 44), (97, true, 19), (98, true, 38), (101, true, 19), (102, true, 38), (107, true, 6), (110, true, 44), (111, true, 44), (114, true, 6), (115, true, 44), (117, true, 32), (118, true, 12), (120, true, 44), (124, true, 6), (125, true, 13), (126, true, 32), (127, true, 38), (129, true, 38), (131, true, 38), (132, true, 38), (137, true, 38), (140, true, 38), (141, true, 38), (142, true, 38), (143, true, 38), (145, false, 462), (147, false, 324)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse363_subset r hr


end ProofLab.Erdos1011N41
