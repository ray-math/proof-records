import ProofLab.Erdos1011N41S10A5L5R253J101T2Sparse34

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_leaf68 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t2_sparse34)
    (cert := [(0, true, 10), (1, true, 2), (2, true, 2), (3, true, 10), (4, true, 10), (5, true, 72), (6, true, 8), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 2), (20, true, 10), (21, true, 10), (29, true, 8), (33, true, 10), (42, true, 10), (43, true, 10), (45, true, 6), (46, true, 2), (47, true, 64), (48, true, 72), (49, true, 62), (50, true, 72), (52, true, 72), (53, true, 52), (54, true, 72), (55, true, 42), (56, true, 20), (58, true, 10), (59, true, 10), (60, true, 10), (62, true, 4), (63, true, 2), (64, true, 2), (68, true, 8), (72, true, 8), (73, true, 8), (74, true, 8), (76, true, 10), (77, true, 20), (78, true, 62), (85, true, 10), (89, true, 3), (90, true, 2), (91, true, 8), (92, true, 8), (93, true, 10), (94, true, 10), (95, true, 10), (128, true, 196), (130, true, 206), (133, false, 72), (134, true, 54), (135, true, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t2_leaf69 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 2 ++ [⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(580, (1 : Int))], some (1 : Int), none⟩, ⟨[(588, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t2_sparse34)
    (cert := [(0, true, 1), (5, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (28, true, 1), (30, true, 1), (31, true, 1), (32, true, 1), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (44, true, 36), (51, true, 15), (52, true, 1), (53, true, 1), (54, true, 22), (57, true, 21), (61, true, 1), (65, true, 1), (66, true, 1), (67, true, 1), (69, true, 1), (70, true, 1), (71, true, 1), (75, true, 1), (79, true, 1), (80, true, 1), (81, true, 1), (82, true, 1), (83, true, 1), (84, true, 16), (86, true, 1), (87, true, 1), (88, true, 1), (91, true, 1), (92, true, 1), (93, true, 1), (94, true, 1), (95, true, 1), (96, true, 1), (97, true, 1), (98, true, 1), (99, true, 1), (100, true, 1), (101, true, 1), (102, true, 1), (103, true, 1), (104, true, 1), (105, true, 1), (106, true, 1), (107, true, 1), (108, true, 1), (109, true, 1), (110, true, 1), (111, true, 1), (112, true, 1), (113, true, 1), (114, true, 1), (115, true, 1), (116, true, 1), (117, true, 1), (118, true, 1), (119, true, 1), (120, true, 1), (121, true, 1), (122, true, 1), (123, true, 1), (124, true, 1), (125, true, 1), (126, true, 1), (127, true, 1), (128, true, 24), (132, true, 36), (133, true, 21), (134, false, 21), (137, false, 15)])
    (bcert := [(1126, false, 1), (1134, false, 1), (1142, false, 1), (1158, false, 1), (1166, false, 1), (1190, false, 1), (1198, false, 1), (1222, false, 1), (1230, false, 1), (1254, false, 1), (1262, false, 1), (1270, false, 1), (1286, false, 1), (1294, false, 1), (1318, false, 1), (1326, false, 1), (1350, false, 1), (1358, false, 1), (1636, false, 1), (1637, false, 1), (1638, false, 1), (1640, false, 1), (1641, false, 1), (1644, false, 1), (1645, false, 1), (1646, false, 1), (1652, false, 1), (1654, false, 1), (1668, false, 1), (1669, false, 1), (1670, false, 1), (1672, false, 1), (1673, false, 1), (1676, false, 1), (1677, false, 1), (1678, false, 1), (1700, false, 1), (1701, false, 1), (1702, false, 1), (1704, false, 1), (1705, false, 1), (1708, false, 1), (1709, false, 1), (1710, false, 1), (1732, false, 1), (1733, false, 1), (1734, false, 1), (1736, false, 1), (1737, false, 1), (1740, false, 1), (1741, false, 1), (1742, false, 1), (1764, false, 1), (1765, false, 1), (1766, false, 1), (1768, false, 1), (1769, false, 1), (1772, false, 1), (1773, false, 1), (1774, false, 1), (1780, false, 1), (1782, false, 1), (1796, false, 1), (1797, false, 1), (1798, false, 1), (1800, false, 1), (1801, false, 1), (1804, false, 1), (1805, false, 1), (1806, false, 1), (1828, false, 1), (1829, false, 1), (1830, false, 1), (1832, false, 1), (1833, false, 1), (1836, false, 1), (1837, false, 1), (1838, false, 1), (1860, false, 1), (1861, false, 1), (1862, false, 1), (1864, false, 1), (1868, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t2_sparse34_subset r hr


end ProofLab.Erdos1011N41
