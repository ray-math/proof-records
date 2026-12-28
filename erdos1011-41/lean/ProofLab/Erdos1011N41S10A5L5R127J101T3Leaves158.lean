import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse158

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf316 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse158)
    (cert := [(2, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (8, true, 10), (9, true, 10), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (16, true, 2), (17, true, 12), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 8), (24, true, 4), (25, true, 5), (26, true, 2), (27, true, 5), (28, true, 5), (29, true, 2), (30, true, 2), (31, true, 12), (32, true, 2), (33, true, 2), (34, true, 12), (35, true, 2), (36, true, 12), (38, true, 12), (39, true, 50), (42, true, 10), (43, true, 10), (44, true, 10), (45, true, 2), (47, true, 2), (49, true, 2), (51, true, 2), (52, true, 12), (54, true, 5), (55, true, 2), (56, true, 5), (58, true, 5), (59, true, 2), (60, true, 2), (61, true, 12), (62, true, 2), (63, true, 2), (64, true, 12), (65, true, 2), (66, true, 12), (67, true, 12), (68, true, 5), (69, true, 2), (71, true, 5), (73, true, 5), (75, true, 2), (76, true, 2), (77, true, 12), (80, true, 2), (81, true, 2), (82, true, 12), (84, true, 2), (86, true, 12), (88, true, 4), (89, true, 8), (90, true, 2), (91, true, 5), (92, true, 5), (93, true, 5), (95, true, 2), (96, true, 4), (97, true, 8), (98, true, 5), (99, true, 10), (101, true, 5), (102, true, 10), (104, true, 2), (105, true, 12), (106, true, 12), (107, true, 2), (108, true, 12), (109, true, 12), (110, true, 12), (111, true, 2), (112, true, 3), (113, true, 10), (114, true, 10), (115, true, 10), (116, true, 8), (117, true, 10), (118, true, 10), (119, true, 10), (122, false, 118), (123, true, 10), (124, true, 10), (125, false, 72), (126, true, 20), (127, true, 10), (128, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse158_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf317 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse158)
    (cert := [(0, true, 9), (1, true, 10), (3, true, 10), (5, true, 10), (7, true, 5), (8, true, 10), (9, true, 10), (10, true, 1), (12, true, 1), (13, true, 1), (15, true, 1), (16, true, 1), (18, true, 11), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 4), (24, true, 7), (25, true, 5), (26, true, 1), (27, true, 5), (28, true, 5), (29, true, 1), (30, true, 1), (31, true, 11), (32, true, 1), (33, true, 1), (34, true, 11), (35, true, 1), (37, true, 11), (38, true, 11), (40, true, 10), (41, true, 40), (42, true, 5), (43, true, 10), (44, true, 10), (46, true, 1), (48, true, 1), (50, true, 1), (51, true, 1), (53, true, 11), (54, true, 5), (55, true, 1), (57, true, 5), (58, true, 5), (59, true, 1), (60, true, 1), (61, true, 11), (62, true, 1), (63, true, 1), (64, true, 11), (65, true, 1), (66, true, 11), (67, true, 11), (68, true, 5), (70, true, 1), (71, true, 5), (72, true, 5), (74, true, 1), (76, true, 1), (78, true, 11), (79, true, 1), (81, true, 1), (83, true, 11), (84, true, 1), (85, true, 3), (87, true, 8), (88, true, 11), (90, true, 1), (91, true, 5), (92, true, 5), (94, true, 5), (95, true, 1), (96, true, 7), (97, true, 4), (99, true, 10), (100, true, 5), (101, true, 5), (102, true, 5), (103, true, 5), (104, true, 1), (105, true, 11), (106, true, 11), (107, true, 1), (108, true, 11), (109, true, 11), (110, true, 11), (111, true, 1), (112, true, 4), (113, true, 10), (114, true, 10), (115, true, 10), (116, true, 10), (117, true, 10), (118, true, 10), (119, true, 10), (122, false, 76), (123, true, 10), (124, true, 10), (125, false, 84), (126, true, 20), (127, true, 5), (128, true, 10), (129, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse158_subset r hr


end ProofLab.Erdos1011N41
