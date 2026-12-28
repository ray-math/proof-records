import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse16

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse16)
    (cert := [(1, true, 10), (3, true, 10), (4, true, 10), (7, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 12), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 12), (25, true, 5), (26, true, 2), (27, true, 5), (29, true, 5), (31, true, 2), (32, true, 2), (34, true, 12), (35, true, 2), (36, true, 2), (37, true, 12), (38, true, 2), (39, true, 12), (42, true, 12), (43, true, 10), (45, true, 10), (46, true, 10), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 6), (53, true, 6), (54, true, 5), (55, true, 2), (56, true, 5), (57, true, 5), (59, true, 2), (60, true, 2), (61, true, 12), (62, true, 2), (63, true, 2), (65, true, 4), (66, true, 8), (67, true, 2), (68, true, 12), (69, true, 12), (71, true, 5), (72, true, 2), (73, true, 5), (76, true, 5), (78, true, 2), (79, true, 2), (82, true, 12), (83, true, 2), (84, true, 2), (85, true, 12), (86, true, 2), (87, true, 12), (89, true, 12), (91, true, 2), (92, true, 5), (95, true, 5), (96, true, 5), (97, true, 2), (98, true, 6), (100, true, 6), (101, true, 5), (102, true, 5), (103, true, 5), (111, true, 5), (112, true, 10), (114, true, 2), (115, true, 12), (116, true, 12), (117, true, 2), (118, true, 12), (119, true, 12), (120, true, 12), (123, true, 2), (124, true, 3), (125, true, 10), (126, true, 10), (127, true, 10), (128, true, 10), (129, true, 8), (130, true, 10), (131, false, 62), (133, false, 100), (135, true, 10), (136, false, 98), (137, true, 10), (138, true, 20), (139, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse16_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse16)
    (cert := [(0, true, 3), (2, true, 3), (5, true, 3), (6, true, 3), (8, true, 3), (9, true, 3), (10, true, 3), (12, true, 3), (18, true, 6), (24, true, 6), (25, true, 6), (28, true, 6), (29, true, 3), (30, true, 3), (33, true, 6), (37, true, 6), (40, true, 6), (41, true, 6), (44, true, 21), (52, true, 3), (53, true, 3), (54, true, 6), (56, true, 6), (58, true, 6), (61, true, 6), (64, true, 3), (66, true, 3), (68, true, 6), (69, true, 6), (70, true, 6), (73, true, 1), (74, true, 1), (75, true, 4), (77, true, 6), (80, true, 3), (81, true, 3), (85, true, 6), (88, true, 6), (90, true, 6), (92, true, 1), (93, true, 7), (94, true, 4), (98, true, 3), (99, true, 3), (101, true, 7), (104, true, 2), (105, true, 3), (106, true, 4), (107, true, 7), (108, true, 1), (109, true, 1), (110, true, 1), (112, true, 12), (113, true, 6), (115, true, 6), (116, true, 6), (118, true, 6), (119, true, 6), (121, true, 6), (122, true, 3), (125, true, 3), (126, true, 3), (129, true, 3), (131, false, 51), (133, false, 45), (134, false, 3), (135, true, 3), (136, true, 3), (137, false, 21)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse16_subset r hr


end ProofLab.Erdos1011N41
