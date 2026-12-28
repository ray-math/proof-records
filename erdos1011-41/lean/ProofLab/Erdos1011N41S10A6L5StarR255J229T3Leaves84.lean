import ProofLab.Erdos1011N41S10A6L5StarR255J229T3Sparse84

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf168 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse84)
    (cert := [(0, true, 68), (2, true, 68), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 72), (9, true, 68), (10, true, 68), (11, true, 68), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 34), (22, true, 34), (23, true, 34), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 4), (28, true, 4), (29, true, 4), (30, true, 4), (31, true, 4), (32, true, 4), (33, true, 4), (34, true, 4), (35, true, 4), (36, true, 4), (37, true, 4), (38, true, 4), (39, true, 4), (40, true, 4), (41, true, 4), (42, true, 4), (43, true, 4), (44, true, 34), (45, true, 4), (46, true, 4), (47, true, 34), (49, true, 34), (50, true, 72), (52, true, 38), (53, true, 100), (54, true, 100), (55, true, 68), (56, true, 4), (57, true, 4), (58, true, 4), (59, true, 34), (60, true, 4), (61, true, 4), (62, true, 4), (63, true, 4), (64, true, 4), (65, true, 4), (67, true, 68), (68, true, 4), (69, true, 4), (70, true, 4), (71, true, 4), (72, true, 4), (73, true, 4), (74, true, 4), (75, true, 4), (76, true, 4), (77, true, 4), (78, true, 34), (80, true, 4), (81, true, 4), (82, true, 72), (83, true, 72), (84, true, 6), (86, true, 102), (88, true, 68), (89, true, 68), (90, true, 36), (92, true, 66), (95, true, 34), (96, true, 32), (97, true, 2), (98, true, 34), (99, true, 68), (101, true, 72), (102, true, 4), (103, true, 4), (104, true, 4), (105, true, 4), (106, true, 4), (107, true, 4), (108, true, 4), (109, true, 34), (111, true, 4), (112, true, 4), (113, true, 4), (114, true, 4), (115, true, 4), (116, true, 4), (117, true, 34), (119, true, 4), (120, true, 4), (121, true, 4), (122, true, 34), (124, true, 4), (125, true, 4), (126, true, 34), (128, true, 4), (129, true, 34), (131, true, 17), (132, true, 17), (133, true, 68), (134, true, 68), (135, true, 68), (136, true, 72), (137, true, 72), (138, true, 72), (139, true, 72), (140, true, 72), (141, true, 72), (142, true, 68), (143, true, 4), (147, true, 110), (148, true, 68), (149, true, 150), (150, true, 136), (151, false, 104), (152, true, 66), (153, true, 34), (154, true, 68)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse84_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t3_leaf169 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 ++ [⟨[(600, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t3_sparse84)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 10), (4, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (21, true, 5), (22, true, 5), (23, true, 5), (44, true, 10), (47, true, 5), (48, true, 10), (49, true, 5), (50, true, 10), (51, true, 10), (53, true, 5), (55, true, 10), (66, true, 60), (79, true, 10), (82, true, 10), (85, true, 6), (86, true, 6), (87, true, 3), (88, true, 10), (90, true, 6), (91, true, 6), (92, true, 3), (93, true, 1), (94, true, 11), (98, true, 5), (99, true, 5), (100, true, 5), (101, true, 10), (110, true, 10), (118, true, 10), (123, true, 10), (127, true, 10), (130, true, 10), (131, true, 5), (133, true, 10), (135, true, 10), (137, true, 10), (139, true, 10), (140, true, 10), (141, true, 10), (142, true, 10), (146, true, 10), (147, true, 20), (148, true, 10), (149, true, 10), (150, true, 10), (152, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t3_sparse84_subset r hr


end ProofLab.Erdos1011N41
