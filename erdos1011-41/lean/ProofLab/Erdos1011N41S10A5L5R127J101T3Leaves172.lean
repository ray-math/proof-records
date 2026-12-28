import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse172

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf344 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse172)
    (cert := [(0, true, 72), (1, true, 72), (2, true, 72), (5, true, 72), (6, true, 72), (7, true, 72), (8, true, 54), (14, true, 126), (19, true, 126), (20, true, 126), (24, true, 126), (25, true, 72), (26, true, 54), (29, true, 126), (32, true, 126), (35, true, 126), (36, true, 126), (37, true, 414), (44, true, 54), (45, true, 72), (47, true, 126), (49, true, 60), (50, true, 66), (52, true, 126), (55, true, 72), (56, true, 54), (60, true, 126), (62, true, 126), (63, true, 126), (64, true, 26), (65, true, 100), (68, true, 80), (69, true, 46), (70, true, 18), (71, true, 108), (74, true, 126), (77, true, 72), (78, true, 54), (80, true, 126), (81, true, 126), (83, true, 120), (84, true, 112), (85, true, 20), (89, true, 72), (90, true, 18), (91, true, 18), (92, true, 18), (93, true, 86), (94, true, 20), (95, true, 146), (97, true, 74), (98, true, 146), (99, true, 20), (100, true, 34), (102, true, 252), (103, true, 126), (105, true, 126), (106, true, 126), (108, true, 126), (109, true, 126), (111, true, 126), (113, true, 63), (115, true, 72), (116, true, 72), (117, true, 72), (118, true, 72), (119, true, 72), (120, false, 54), (122, true, 72), (123, false, 936), (124, true, 72), (125, false, 1062), (126, false, 414)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse172_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf345 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse172)
    (cert := [(1, true, 38), (2, true, 38), (3, true, 38), (4, true, 38), (5, true, 38), (6, true, 38), (7, true, 38), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 44), (15, true, 6), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 44), (21, true, 38), (22, true, 6), (23, true, 38), (25, true, 38), (27, true, 6), (28, true, 6), (29, true, 44), (30, true, 6), (31, true, 6), (32, true, 44), (33, true, 6), (34, true, 44), (36, true, 44), (38, true, 114), (39, true, 6), (40, true, 6), (41, true, 6), (42, true, 6), (43, true, 12), (45, true, 32), (46, true, 38), (48, true, 6), (50, true, 38), (51, true, 76), (53, true, 6), (54, true, 6), (55, true, 12), (57, true, 32), (58, true, 6), (59, true, 6), (60, true, 44), (61, true, 6), (62, true, 44), (63, true, 44), (65, true, 38), (66, true, 6), (67, true, 38), (70, true, 38), (72, true, 6), (73, true, 6), (74, true, 44), (75, true, 6), (76, true, 6), (77, true, 12), (78, true, 32), (79, true, 6), (80, true, 44), (81, true, 44), (82, true, 6), (83, true, 38), (85, true, 38), (86, true, 6), (87, true, 14), (88, true, 8), (89, true, 2), (90, true, 20), (96, true, 76), (99, true, 38), (101, true, 76), (103, true, 38), (104, true, 6), (105, true, 44), (106, true, 44), (107, true, 6), (108, true, 44), (109, true, 44), (110, true, 44), (112, true, 6), (113, true, 13), (114, true, 38), (116, true, 38), (117, true, 32), (118, true, 38), (119, true, 38), (122, true, 38), (123, false, 462), (124, true, 38), (125, false, 324), (126, true, 114), (127, false, 114)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse172_subset r hr


end ProofLab.Erdos1011N41
