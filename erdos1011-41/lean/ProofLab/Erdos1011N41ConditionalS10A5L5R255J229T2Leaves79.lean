import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Sparse79
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_leaf158 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩, ⟨[(588, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], none, some (0 : Int)⟩, ⟨[(588, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse79)
    (cert := [(48, true, 1), (49, true, 1), (52, true, 1), (62, true, 1), (63, true, 1), (64, true, 1), (165, true, 1), (168, true, 2), (171, false, 1), (174, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse79_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l5_R255J229t2_leaf159 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR255Rows ++ [⟨[(549, (1 : Int))], none, some (0 : Int)⟩, ⟨[(550, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse79)
    (cert := [(0, true, 3540), (1, true, 120), (2, true, 180), (3, true, 3360), (4, true, 3360), (5, true, 1560), (6, true, 2280), (7, true, 180), (8, true, 180), (9, true, 180), (10, true, 180), (11, true, 180), (12, true, 180), (13, true, 2770), (14, true, 180), (15, true, 1680), (16, true, 1680), (17, true, 180), (18, true, 1680), (19, true, 180), (20, true, 180), (21, true, 180), (22, true, 180), (23, true, 180), (24, true, 180), (25, true, 180), (26, true, 180), (27, true, 180), (28, true, 180), (29, true, 180), (30, true, 2770), (31, true, 180), (32, true, 180), (33, true, 180), (34, true, 180), (35, true, 180), (36, true, 180), (37, true, 180), (38, true, 180), (39, true, 180), (40, true, 180), (41, true, 2770), (42, true, 180), (43, true, 180), (44, true, 60), (45, true, 120), (46, true, 180), (47, true, 3360), (48, true, 35780), (49, true, 35780), (50, true, 10490), (51, true, 2770), (53, true, 180), (54, true, 180), (55, true, 1800), (56, true, 1080), (57, true, 180), (58, true, 21930), (59, true, 2770), (60, true, 180), (61, true, 2770), (62, true, 180), (65, true, 1680), (66, true, 1680), (67, true, 180), (68, true, 1680), (69, true, 180), (70, true, 180), (71, true, 180), (72, true, 180), (73, true, 180), (74, true, 180), (75, true, 180), (76, true, 180), (77, true, 180), (78, true, 180), (79, true, 180), (80, true, 590), (81, true, 2180), (82, true, 180), (83, true, 180), (84, true, 180), (85, true, 180), (86, true, 180), (87, true, 180), (88, true, 180), (89, true, 180), (90, true, 180), (91, true, 180), (92, true, 2770), (93, true, 180), (94, true, 180), (95, true, 180), (96, true, 180), (97, true, 180), (98, true, 2770), (99, true, 180), (100, true, 180), (101, true, 180), (102, true, 180), (103, true, 590), (104, true, 2180), (105, true, 60), (106, true, 120), (107, true, 1000), (108, true, 1180), (109, true, 590), (110, true, 180), (111, true, 1908), (112, true, 1908), (113, true, 1224), (114, true, 1680), (115, true, 1680), (116, true, 1680), (117, true, 180), (118, true, 3360), (119, true, 2088), (120, true, 2088), (121, true, 864), (122, true, 228), (123, true, 3588), (124, true, 180), (125, true, 2770), (126, true, 180), (127, true, 180), (128, true, 180), (129, true, 180), (130, true, 180), (131, true, 2770), (132, true, 180), (133, true, 180), (134, true, 180), (135, true, 180), (136, true, 2770), (137, true, 180), (138, true, 2770), (139, true, 180), (140, true, 180), (141, true, 2770), (142, true, 180), (143, true, 180), (144, true, 180), (145, true, 180), (146, true, 2770), (147, true, 180), (148, true, 2770), (149, true, 180), (150, true, 2770), (151, true, 180), (152, true, 2770), (153, true, 180), (154, true, 2770), (155, true, 1385), (156, true, 295), (157, true, 3540), (158, true, 3540), (159, true, 3540), (160, true, 3540), (161, true, 14030), (162, true, 11260), (163, true, 25470), (164, true, 25470), (165, true, 35960), (166, true, 3240), (167, true, 180), (168, true, 74920), (169, false, 180), (170, false, 10490), (171, false, 180), (172, true, 2880), (173, false, 21930)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l5_R255J229t2_sparse79_subset r hr

end ProofLab.Erdos1011N41
