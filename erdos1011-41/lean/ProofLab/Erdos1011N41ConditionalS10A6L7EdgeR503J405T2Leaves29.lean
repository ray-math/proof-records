import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Sparse29
import ProofLab.Erdos1011N41ConditionalS10A6L7EdgeR503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf58 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse29)
    (cert := [(4, true, 1), (32, true, 1), (36, true, 1), (37, true, 1), (152, false, 1), (153, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse29_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a6l7edge_R503J405t2_leaf59 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503E15Rows ++ [⟨[(520, (1 : Int))], some (1 : Int), none⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse29)
    (cert := [(0, true, 222), (1, true, 180), (2, true, 126), (3, true, 168), (4, true, 222), (5, true, 126), (6, true, 126), (7, true, 126), (8, true, 126), (9, true, 114), (10, true, 12), (11, true, 126), (12, true, 126), (13, true, 54), (14, true, 42), (15, true, 42), (16, true, 42), (17, true, 54), (18, true, 7), (19, true, 7), (20, true, 54), (21, true, 42), (22, true, 42), (23, true, 42), (24, true, 54), (25, true, 7), (26, true, 7), (27, true, 18), (28, true, 36), (29, true, 42), (30, true, 42), (31, true, 42), (33, true, 168), (34, true, 168), (35, true, 54), (38, true, 7), (39, true, 7), (40, true, 18), (41, true, 36), (42, true, 126), (43, true, 120), (44, true, 132), (45, true, 126), (46, true, 126), (47, true, 120), (48, true, 132), (49, true, 36), (50, true, 12), (51, true, 18), (52, true, 258), (53, true, 1470), (54, true, 126), (55, true, 54), (56, true, 252), (57, true, 252), (58, true, 12), (59, true, 12), (60, true, 54), (61, true, 21), (62, true, 21), (63, true, 42), (64, true, 42), (65, true, 12), (66, true, 12), (67, true, 54), (68, true, 54), (69, true, 54), (70, true, 12), (71, true, 12), (72, true, 54), (73, true, 21), (74, true, 21), (75, true, 42), (76, true, 42), (77, true, 12), (78, true, 12), (79, true, 54), (80, true, 54), (81, true, 54), (82, true, 12), (83, true, 12), (84, true, 54), (85, true, 42), (86, true, 84), (87, true, 42), (88, true, 42), (89, true, 84), (90, true, 84), (91, true, 42), (92, true, 84), (93, true, 12), (94, true, 12), (95, true, 54), (96, true, 54), (97, true, 54), (98, true, 12), (99, true, 12), (100, true, 96), (101, true, 42), (102, true, 21), (103, true, 138), (104, true, 180), (105, true, 180), (106, true, 180), (107, true, 180), (108, true, 222), (109, true, 222), (110, true, 126), (111, true, 7), (112, true, 89), (113, true, 47), (114, true, 5), (115, true, 5), (116, true, 47), (117, true, 42), (118, true, 42), (119, true, 5), (120, true, 5), (121, true, 47), (122, true, 47), (123, true, 47), (124, true, 5), (125, true, 5), (126, true, 47), (127, true, 42), (128, true, 42), (129, true, 5), (130, true, 5), (131, true, 47), (132, true, 47), (133, true, 47), (134, true, 5), (135, true, 5), (136, true, 47), (137, true, 42), (138, true, 42), (139, true, 5), (140, true, 5), (141, true, 47), (142, true, 47), (143, true, 47), (144, true, 5), (145, true, 5), (146, true, 47), (147, true, 42), (148, true, 47), (149, true, 47), (150, true, 42), (151, false, 42), (152, true, 336), (153, false, 1596)])
    (bcert := [(1132, false, 47), (1133, false, 47), (1134, false, 47), (1164, false, 47), (1165, false, 47), (1166, false, 47), (1196, false, 47), (1198, false, 47), (1260, false, 47), (1261, false, 5), (1262, false, 47), (1292, false, 47), (1293, false, 5), (1294, false, 47), (1388, false, 47), (1389, false, 5), (1390, false, 47), (1420, false, 47), (1421, false, 5), (1422, false, 47), (1516, false, 47), (1517, false, 5), (1518, false, 47), (1548, false, 47), (1549, false, 5), (1550, false, 47), (1636, false, 42), (1637, false, 42), (1638, false, 42), (1640, false, 42), (1641, false, 42), (1652, false, 42), (1654, false, 42), (1668, false, 42), (1669, false, 42), (1670, false, 42), (1672, false, 42), (1673, false, 42), (1700, false, 42), (1702, false, 42), (1764, false, 42), (1766, false, 42), (1780, false, 42), (1782, false, 42), (1796, false, 42), (1798, false, 42), (1892, false, 42), (1894, false, 42), (1908, false, 42), (1910, false, 42), (1924, false, 42), (1926, false, 42), (2020, false, 42), (2022, false, 42), (2036, false, 42), (2038, false, 42), (2052, false, 42), (2054, false, 42)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a6l7edge_R503J405t2_sparse29_subset r hr

end ProofLab.Erdos1011N41
