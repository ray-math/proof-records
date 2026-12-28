import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Sparse85
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_leaf170 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse85)
    (cert := [(0, true, 40), (1, true, 10), (2, true, 10), (3, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 40), (17, true, 10), (19, true, 5), (20, true, 5), (22, true, 5), (34, true, 10), (45, true, 10), (50, true, 50), (51, true, 50), (52, true, 40), (53, true, 50), (54, true, 10), (61, true, 10), (63, true, 10), (65, true, 90), (67, true, 5), (68, true, 5), (70, true, 5), (82, true, 10), (94, true, 10), (101, true, 10), (107, true, 10), (113, true, 10), (115, true, 6), (116, true, 6), (117, true, 3), (118, true, 5), (119, true, 5), (120, true, 5), (122, true, 10), (123, true, 6), (124, true, 6), (125, true, 3), (126, true, 1), (127, true, 11), (129, true, 10), (136, true, 10), (142, true, 10), (145, true, 10), (149, true, 10), (155, true, 10), (158, true, 10), (160, true, 10), (163, true, 10), (166, true, 10), (167, true, 5), (170, true, 40), (171, true, 40), (172, true, 50), (173, true, 50), (174, true, 40), (175, true, 40), (176, true, 50), (177, true, 50), (178, true, 50), (179, true, 10), (181, true, 50), (183, true, 140), (185, false, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse85_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_leaf171 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse85)
    (cert := [(0, true, 3685), (4, true, 45), (6, true, 810), (7, true, 810), (8, true, 450), (9, true, 315), (10, true, 2830), (11, true, 45), (12, true, 45), (13, true, 45), (14, true, 45), (15, true, 45), (16, true, 45), (17, true, 355), (18, true, 45), (19, true, 405), (20, true, 405), (21, true, 45), (22, true, 405), (23, true, 45), (24, true, 45), (25, true, 45), (26, true, 45), (27, true, 45), (28, true, 45), (29, true, 45), (30, true, 45), (31, true, 45), (32, true, 45), (33, true, 45), (34, true, 355), (35, true, 45), (36, true, 45), (37, true, 45), (38, true, 45), (39, true, 45), (40, true, 45), (41, true, 45), (42, true, 45), (43, true, 45), (44, true, 45), (45, true, 355), (46, true, 45), (47, true, 45), (48, true, 45), (49, true, 45), (50, true, 3640), (51, true, 3640), (52, true, 3285), (53, true, 3640), (54, true, 355), (55, true, 45), (56, true, 45), (57, true, 45), (58, true, 360), (59, true, 495), (60, true, 45), (61, true, 355), (62, true, 45), (63, true, 355), (64, true, 45), (66, true, 810), (67, true, 405), (68, true, 405), (69, true, 45), (70, true, 405), (71, true, 45), (72, true, 45), (73, true, 45), (74, true, 45), (75, true, 45), (76, true, 45), (77, true, 45), (78, true, 45), (79, true, 45), (80, true, 45), (81, true, 45), (83, true, 355), (84, true, 45), (85, true, 45), (86, true, 45), (87, true, 45), (88, true, 45), (89, true, 45), (90, true, 45), (91, true, 45), (92, true, 45), (93, true, 45), (95, true, 355), (96, true, 45), (97, true, 45), (98, true, 45), (99, true, 45), (100, true, 45), (102, true, 355), (103, true, 45), (104, true, 45), (105, true, 45), (106, true, 45), (108, true, 255), (109, true, 100), (110, true, 45), (111, true, 100), (112, true, 155), (113, true, 100), (114, true, 45), (115, true, 459), (116, true, 459), (117, true, 297), (118, true, 405), (119, true, 405), (120, true, 405), (121, true, 45), (122, true, 810), (123, true, 504), (124, true, 504), (125, true, 207), (126, true, 54), (127, true, 864), (128, true, 45), (130, true, 355), (131, true, 45), (132, true, 45), (133, true, 45), (134, true, 45), (135, true, 45), (137, true, 355), (138, true, 45), (139, true, 45), (140, true, 45), (141, true, 45), (143, true, 355), (144, true, 45), (146, true, 355), (147, true, 45), (148, true, 45), (150, true, 355), (151, true, 45), (152, true, 45), (153, true, 45), (154, true, 45), (156, true, 355), (157, true, 45), (158, true, 355), (159, true, 45), (161, true, 355), (162, true, 45), (163, true, 355), (164, true, 45), (165, true, 355), (168, true, 355), (169, true, 50), (170, true, 3685), (171, true, 3685), (172, true, 3685), (173, true, 3685), (174, true, 3330), (175, true, 3685), (176, true, 3685), (177, true, 3685), (178, true, 3685), (179, true, 810), (180, true, 45), (181, true, 3640), (182, false, 45), (183, true, 10565), (184, true, 855), (185, true, 810)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse85_subset r hr

end ProofLab.Erdos1011N41
