import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse94

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf188 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse94)
    (cert := [(0, true, 54), (2, true, 57), (3, true, 57), (4, true, 57), (6, true, 57), (7, true, 57), (8, true, 57), (9, true, 3), (10, true, 3), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 117), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 117), (23, true, 114), (25, true, 3), (26, true, 114), (28, true, 57), (29, true, 57), (30, true, 3), (31, true, 3), (32, true, 117), (33, true, 3), (34, true, 3), (35, true, 117), (36, true, 3), (37, true, 117), (38, true, 117), (39, true, 399), (41, true, 3), (42, true, 3), (44, true, 3), (46, true, 3), (48, true, 36), (49, true, 54), (50, true, 27), (52, true, 114), (53, true, 3), (56, true, 114), (58, true, 114), (59, true, 3), (60, true, 3), (61, true, 117), (62, true, 3), (63, true, 3), (65, true, 33), (67, true, 54), (68, true, 30), (69, true, 3), (70, true, 117), (71, true, 117), (73, true, 114), (74, true, 3), (76, true, 95), (78, true, 19), (80, true, 114), (81, true, 3), (84, true, 3), (85, true, 51), (86, true, 18), (87, true, 48), (90, true, 3), (91, true, 3), (92, true, 117), (93, true, 3), (94, true, 117), (95, true, 117), (96, true, 3), (98, true, 76), (99, true, 133), (100, true, 19), (103, true, 3), (104, true, 54), (106, true, 48), (107, true, 15), (108, true, 19), (109, true, 38), (110, true, 19), (111, true, 19), (112, true, 133), (113, true, 76), (114, true, 133), (115, true, 57), (117, true, 228), (118, true, 3), (119, true, 117), (120, true, 117), (121, true, 3), (122, true, 117), (123, true, 117), (124, true, 117), (126, true, 3), (127, true, 54), (128, true, 57), (131, true, 57), (132, true, 57), (133, true, 57), (134, false, 789), (135, true, 57), (136, false, 1143), (137, true, 57), (141, false, 114), (142, false, 399)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse94_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf189 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse94)
    (cert := [(0, true, 232), (1, true, 304), (3, true, 304), (5, true, 304), (6, true, 304), (7, true, 304), (8, true, 38), (9, true, 72), (10, true, 72), (11, true, 72), (13, true, 72), (14, true, 72), (15, true, 414), (16, true, 72), (17, true, 72), (18, true, 72), (19, true, 72), (20, true, 414), (21, true, 76), (22, true, 266), (24, true, 72), (26, true, 228), (27, true, 114), (28, true, 342), (30, true, 72), (31, true, 72), (32, true, 414), (33, true, 72), (34, true, 72), (35, true, 414), (36, true, 72), (37, true, 414), (38, true, 414), (40, true, 988), (41, true, 72), (43, true, 72), (45, true, 72), (46, true, 72), (47, true, 182), (50, true, 232), (51, true, 38), (52, true, 304), (54, true, 72), (55, true, 76), (56, true, 266), (57, true, 722), (59, true, 72), (60, true, 72), (61, true, 414), (62, true, 72), (64, true, 72), (65, true, 122), (66, true, 132), (67, true, 160), (69, true, 72), (70, true, 414), (71, true, 414), (72, true, 38), (73, true, 304), (75, true, 72), (76, true, 304), (77, true, 38), (79, true, 304), (80, true, 38), (82, true, 72), (83, true, 72), (85, true, 150), (87, true, 16), (88, true, 88), (89, true, 160), (90, true, 72), (91, true, 72), (92, true, 414), (93, true, 72), (94, true, 414), (95, true, 414), (97, true, 72), (98, true, 152), (101, true, 190), (102, true, 342), (103, true, 72), (104, true, 232), (105, true, 10), (106, true, 172), (112, true, 684), (114, true, 304), (115, true, 38), (116, true, 684), (118, true, 72), (119, true, 414), (120, true, 414), (121, true, 72), (122, true, 414), (123, true, 414), (125, true, 414), (126, true, 72), (127, true, 99), (129, true, 304), (130, true, 304), (132, true, 304), (133, true, 304), (134, false, 3656), (135, true, 304), (136, false, 4142), (137, true, 304), (141, false, 342), (142, true, 988), (143, false, 1064)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse94_subset r hr


end ProofLab.Erdos1011N41
