import ProofLab.Erdos1011N41S10A5L5R495J229T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R495J229t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 495 229 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 495 229 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R495J229t2_sparse1)
    (cert := [(1, true, 20), (2, true, 20), (3, true, 20), (6, true, 20), (8, true, 20), (10, true, 20), (11, true, 5), (12, true, 20), (13, true, 20), (14, true, 20), (16, true, 20), (17, true, 10), (18, true, 15), (19, true, 20), (21, true, 10), (22, true, 20), (23, true, 10), (25, true, 15), (27, true, 20), (28, true, 15), (29, true, 195), (31, true, 15), (33, true, 17), (34, true, 17), (35, true, 11), (38, true, 30), (42, true, 30), (45, true, 30), (49, true, 30), (52, true, 30), (55, true, 30), (58, true, 20), (59, true, 10), (60, true, 30), (62, true, 20), (63, true, 10), (64, true, 15), (68, true, 17), (69, true, 11), (70, true, 17), (71, true, 12), (72, true, 32), (73, true, 10), (92, true, 15), (100, true, 20), (101, true, 20), (103, true, 20), (104, true, 20), (128, true, 20), (129, false, 195)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R495J229t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 495 229 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 495 229 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R495J229t2_sparse1)
    (cert := [(0, true, 1027), (1, true, 250), (4, true, 250), (5, true, 520), (7, true, 777), (9, true, 770), (10, true, 507), (12, true, 770), (13, true, 539), (14, true, 770), (15, true, 231), (18, true, 407), (20, true, 231), (24, true, 231), (25, true, 407), (26, true, 44), (27, true, 770), (28, true, 407), (30, true, 770), (31, true, 407), (32, true, 44), (33, true, 363), (34, true, 363), (35, true, 451), (36, true, 257), (37, true, 257), (39, true, 231), (40, true, 255), (41, true, 2), (43, true, 231), (44, true, 257), (46, true, 231), (47, true, 1), (48, true, 256), (50, true, 77), (51, true, 154), (53, true, 231), (54, true, 257), (56, true, 77), (57, true, 154), (58, true, 231), (61, true, 231), (62, true, 231), (64, true, 407), (65, true, 44), (66, true, 44), (67, true, 44), (68, true, 363), (69, true, 451), (70, true, 363), (72, true, 689), (73, true, 125), (74, true, 257), (75, true, 257), (76, true, 257), (77, true, 257), (78, true, 257), (79, true, 254), (80, true, 3), (81, true, 4), (82, true, 253), (83, true, 257), (84, true, 257), (85, true, 257), (86, true, 2), (87, true, 255), (88, true, 256), (89, true, 1), (90, true, 257), (91, true, 22), (93, true, 209), (94, true, 154), (95, true, 1027), (96, true, 1027), (97, true, 796), (98, true, 1027), (99, true, 1027), (100, true, 1027), (101, true, 1027), (102, true, 1027), (103, true, 1027), (104, true, 770), (105, true, 514), (106, true, 257), (107, true, 257), (108, true, 257), (109, true, 257), (110, true, 257), (111, true, 257), (112, true, 257), (113, true, 257), (114, true, 257), (115, true, 257), (116, true, 257), (117, true, 257), (118, true, 257), (119, true, 257), (120, true, 257), (121, true, 257), (122, true, 257), (123, true, 257), (124, true, 257), (125, true, 257), (126, true, 257), (127, true, 257), (128, true, 770), (129, true, 770)])
    (bcert := [(1140, false, 257), (1142, false, 257), (1144, false, 257), (1172, false, 257), (1176, false, 257), (1204, false, 257), (1208, false, 257), (1236, false, 257), (1240, false, 257), (1268, false, 257), (1272, false, 257), (1300, false, 257), (1304, false, 257), (1332, false, 257), (1336, false, 257), (1364, false, 257), (1368, false, 257), (1396, false, 257), (1398, false, 257), (1636, false, 257), (1637, false, 257), (1638, false, 257), (1640, false, 257), (1641, false, 257), (1644, false, 257), (1646, false, 257), (1668, false, 257), (1669, false, 257), (1672, false, 257), (1673, false, 257), (1700, false, 257), (1701, false, 257), (1704, false, 257), (1705, false, 257), (1732, false, 257), (1733, false, 257), (1736, false, 257), (1737, false, 257), (1764, false, 257), (1765, false, 257), (1768, false, 257), (1769, false, 257), (1796, false, 257), (1797, false, 257), (1800, false, 257), (1801, false, 257), (1828, false, 257), (1829, false, 257), (1832, false, 257), (1833, false, 257), (1860, false, 257), (1861, false, 257), (1864, false, 257), (1892, false, 257), (1894, false, 257), (1900, false, 257), (1902, false, 257)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R495J229t2_sparse1_subset r hr


end ProofLab.Erdos1011N41
