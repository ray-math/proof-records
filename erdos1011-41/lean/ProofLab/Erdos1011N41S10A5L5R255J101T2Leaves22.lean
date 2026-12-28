import ProofLab.Erdos1011N41S10A5L5R255J101T2Sparse22

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_leaf44 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t2_sparse22)
    (cert := [(0, true, 862), (1, true, 796), (2, true, 66), (3, true, 264), (4, true, 796), (7, true, 66), (8, true, 116), (11, true, 202), (12, true, 136), (13, true, 66), (14, true, 680), (15, true, 594), (16, true, 660), (17, true, 524), (18, true, 202), (19, true, 136), (21, true, 1194), (22, true, 66), (23, true, 66), (24, true, 66), (25, true, 66), (26, true, 66), (27, true, 66), (28, true, 66), (29, true, 66), (30, true, 66), (31, true, 66), (32, true, 66), (33, true, 66), (34, true, 66), (35, true, 4), (36, true, 4), (37, true, 4), (38, true, 66), (39, true, 66), (40, true, 66), (41, true, 66), (42, true, 66), (43, true, 66), (44, true, 66), (45, true, 796), (47, true, 796), (48, true, 398), (49, true, 66), (50, true, 66), (51, true, 66), (52, true, 4), (53, true, 66), (54, true, 66), (55, true, 66), (56, true, 66), (57, true, 66), (58, true, 66), (59, true, 66), (60, true, 66), (61, true, 796), (62, true, 4), (63, true, 4), (64, true, 1726), (65, true, 66), (66, true, 7164), (68, true, 66), (69, true, 66), (70, true, 66), (72, true, 66), (73, true, 66), (74, true, 66), (75, true, 1990), (77, true, 66), (78, true, 66), (79, true, 66), (80, true, 4), (81, true, 796), (82, true, 796), (83, true, 66), (84, true, 66), (85, true, 66), (86, true, 66), (87, true, 66), (88, true, 66), (89, true, 66), (90, true, 66), (91, true, 850), (92, true, 858), (93, true, 286), (94, true, 838), (95, true, 858), (96, true, 298), (98, true, 8), (99, true, 330), (100, true, 1664), (101, true, 8), (102, true, 66), (105, true, 1990), (106, true, 66), (107, true, 66), (108, true, 66), (109, true, 796), (110, true, 398), (111, true, 796), (112, true, 66), (113, true, 66), (114, true, 66), (115, true, 1990), (117, true, 1990), (119, true, 66), (120, true, 858), (121, true, 858), (122, true, 278), (123, true, 8), (125, true, 8), (128, true, 4), (129, true, 8), (130, true, 4), (131, true, 66), (132, true, 66), (133, true, 66), (134, true, 4), (135, true, 991), (136, true, 796), (137, true, 598), (138, true, 862), (139, true, 862), (140, true, 862), (141, true, 796), (142, true, 66), (146, true, 1592), (148, true, 796), (149, false, 1730), (150, false, 7164)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R255J101t2_sparse22_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J101t2_leaf45 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 101 2 ++ [⟨[(998, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J101t2_sparse22)
    (cert := [(0, true, 1), (4, true, 15), (5, true, 15), (6, true, 1), (7, true, 16), (8, true, 12), (9, true, 15), (10, true, 15), (12, true, 1), (13, true, 1), (14, true, 4), (15, true, 16), (16, true, 15), (17, true, 14), (19, true, 1), (20, true, 15), (21, true, 16), (35, true, 1), (36, true, 1), (37, true, 1), (46, true, 16), (48, true, 16), (52, true, 1), (61, true, 16), (62, true, 1), (63, true, 1), (64, true, 2), (67, true, 16), (71, true, 112), (76, true, 32), (80, true, 1), (81, true, 16), (82, true, 16), (91, true, 14), (92, true, 11), (93, true, 8), (94, true, 15), (95, true, 15), (96, true, 3), (97, true, 2), (99, true, 15), (100, true, 18), (101, true, 2), (103, true, 16), (104, true, 16), (111, true, 32), (116, true, 32), (118, true, 32), (120, true, 13), (121, true, 15), (122, true, 5), (124, true, 2), (126, true, 2), (127, true, 1), (129, true, 2), (130, true, 1), (134, true, 1), (135, true, 15), (136, true, 16), (137, true, 16), (138, true, 1), (139, true, 1), (140, true, 1), (141, true, 16), (146, true, 32), (148, true, 16), (149, false, 3), (150, true, 16), (151, false, 112)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R255J101t2_sparse22_subset r hr


end ProofLab.Erdos1011N41
