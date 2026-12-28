import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Sparse69
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf138 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse69)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 1), (4, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (10, true, 1), (11, true, 2), (12, true, 1), (13, true, 1), (14, true, 1), (27, true, 2), (28, true, 2), (29, true, 2), (32, true, 2), (33, true, 1), (35, true, 3), (37, true, 1), (38, true, 2), (39, true, 1), (42, true, 2), (43, true, 4), (44, true, 4), (48, true, 1), (50, true, 2), (51, true, 2), (53, true, 2), (55, true, 2), (62, true, 2), (69, true, 2), (73, true, 2), (75, true, 2), (77, true, 2), (80, true, 1), (82, true, 2), (83, true, 2), (84, true, 2), (86, true, 2), (88, true, 2), (89, true, 2), (108, true, 4), (109, false, 2), (112, true, 2), (113, true, 3), (114, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse69_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l7_R503J405t2_leaf139 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR503Rows ++ [⟨[(516, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(518, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse69)
    (cert := [(0, true, 10), (1, true, 3), (3, true, 8), (7, true, 7), (9, true, 4), (10, true, 5), (11, true, 7), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 2), (20, true, 1), (21, true, 3), (22, true, 3), (23, true, 2), (24, true, 1), (25, true, 3), (26, true, 4), (28, true, 4), (29, true, 4), (30, true, 3), (31, true, 3), (32, true, 1), (33, true, 2), (34, true, 12), (35, true, 2), (36, true, 4), (37, true, 2), (38, true, 1), (39, true, 5), (40, true, 2), (41, true, 4), (43, true, 2), (45, true, 7), (46, true, 27), (47, true, 5), (48, true, 1), (49, true, 5), (52, true, 4), (53, true, 25), (54, true, 21), (55, true, 4), (56, true, 2), (57, true, 1), (58, true, 1), (59, true, 2), (60, true, 2), (61, true, 2), (63, true, 4), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (70, true, 4), (71, true, 2), (72, true, 2), (74, true, 4), (76, true, 4), (78, true, 2), (79, true, 2), (80, true, 2), (81, true, 7), (82, true, 10), (83, true, 10), (84, true, 6), (85, true, 10), (86, true, 7), (87, true, 7), (88, true, 10), (89, true, 4), (90, true, 5), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 2), (95, true, 2), (96, true, 2), (97, true, 2), (98, true, 2), (99, true, 2), (100, true, 2), (101, true, 2), (102, true, 2), (103, true, 2), (104, true, 2), (105, true, 2), (106, true, 3), (107, true, 3), (108, true, 8), (109, false, 1), (110, false, 12), (112, true, 25), (114, true, 39), (115, false, 3), (116, false, 21)])
    (bcert := [(1132, false, 3), (1133, false, 3), (1134, false, 3), (1164, false, 3), (1166, false, 3), (1196, false, 3), (1198, false, 3), (1260, false, 3), (1261, false, 3), (1262, false, 3), (1388, false, 3), (1389, false, 3), (1390, false, 3), (1516, false, 3), (1517, false, 3), (1518, false, 3), (1636, false, 3), (1637, false, 3), (1638, false, 3), (1640, false, 3), (1641, false, 3), (1644, false, 1), (1645, false, 1), (1646, false, 1), (1652, false, 3), (1654, false, 3), (1668, false, 3), (1670, false, 3), (1676, false, 1), (1678, false, 1), (1700, false, 3), (1702, false, 3), (1708, false, 1), (1710, false, 1), (1716, false, 3), (1718, false, 3), (1764, false, 3), (1765, false, 3), (1766, false, 3), (1768, false, 3), (1769, false, 3), (1772, false, 1), (1773, false, 1), (1774, false, 1), (1892, false, 3), (1893, false, 3), (1894, false, 3), (1896, false, 3), (1897, false, 3), (1900, false, 1), (1901, false, 1), (1902, false, 1), (2020, false, 3), (2021, false, 3), (2022, false, 3), (2024, false, 3), (2025, false, 3), (2028, false, 1), (2029, false, 1), (2030, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_cond_s10a5l7_R503J405t2_sparse69_subset r hr

end ProofLab.Erdos1011N41
