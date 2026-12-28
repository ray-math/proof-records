import ProofLab.Erdos1011N41S9A5L5R125J101T3Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t3_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t3_sparse10)
    (cert := [(0, true, 28), (1, true, 14), (2, true, 22), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 10), (14, true, 10), (15, true, 2), (16, true, 14), (17, true, 8), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 22), (27, true, 24), (28, true, 24), (29, true, 22), (30, true, 22), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 22), (37, true, 22), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 22), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 22), (52, true, 2), (53, true, 4), (54, true, 24), (55, true, 16), (56, true, 18), (57, true, 4), (58, true, 26), (59, true, 6), (60, true, 12), (61, true, 22), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 22), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 22), (72, true, 14), (73, true, 8), (74, true, 22), (75, true, 11), (76, true, 26), (77, true, 26), (78, true, 26), (79, true, 26), (80, true, 28), (81, true, 22), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 2), (87, true, 2), (88, true, 2), (89, true, 2), (90, true, 2), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 2), (95, true, 2), (96, true, 2), (97, true, 2), (98, true, 2), (99, true, 2), (100, true, 2), (101, true, 2), (102, true, 2), (103, true, 2), (104, true, 2), (105, true, 2), (106, true, 2), (107, true, 2), (108, true, 2), (109, true, 2), (110, true, 2), (111, true, 2), (112, true, 2), (113, true, 2), (114, true, 2), (115, true, 2), (116, true, 2), (117, true, 2), (118, true, 2), (119, true, 2), (120, true, 2), (121, true, 2), (122, true, 2), (123, true, 2), (124, true, 2), (125, true, 2), (126, true, 2), (127, true, 2), (128, true, 92)])
    (bcert := [(1252, false, 2), (1253, false, 2), (1256, false, 2), (1257, false, 2), (1260, false, 2), (1268, false, 2), (1284, false, 2), (1316, false, 2), (1348, false, 2), (1380, false, 2), (1381, false, 2), (1384, false, 2), (1385, false, 2), (1388, false, 2), (1396, false, 2), (1412, false, 2), (1444, false, 2), (1476, false, 2), (1508, false, 2), (1509, false, 2), (1512, false, 2), (1513, false, 2), (1516, false, 2), (1524, false, 2), (1540, false, 2), (1572, false, 2), (1604, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t3_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
