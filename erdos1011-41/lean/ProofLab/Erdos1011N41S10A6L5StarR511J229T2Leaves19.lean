import ProofLab.Erdos1011N41S10A6L5StarR511J229T2Sparse19

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J229t2_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(29, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(29, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J229t2_sparse19)
    (cert := [(0, true, 24), (4, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 18), (9, true, 14), (10, true, 4), (11, true, 2), (12, true, 16), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 6), (31, true, 6), (32, true, 6), (33, true, 6), (34, true, 6), (35, true, 6), (36, true, 6), (37, true, 6), (38, true, 6), (39, true, 6), (40, true, 6), (43, true, 6), (44, true, 6), (45, true, 6), (46, true, 6), (47, true, 2), (48, true, 18), (49, true, 18), (50, true, 18), (51, true, 4), (52, true, 4), (54, true, 4), (55, true, 4), (57, true, 4), (59, true, 4), (63, true, 18), (65, true, 4), (67, true, 18), (68, true, 2), (69, true, 14), (70, true, 2), (72, true, 18), (73, true, 4), (75, true, 18), (77, true, 16), (78, true, 2), (79, true, 6), (80, true, 4), (81, true, 8), (82, true, 4), (83, true, 4), (84, true, 4), (85, true, 4), (86, true, 2), (87, true, 2), (88, true, 4), (92, true, 4), (93, true, 4), (94, true, 4), (95, true, 4), (96, true, 2), (97, true, 2), (98, true, 2), (99, true, 2), (101, true, 4), (102, true, 4), (103, true, 4), (105, true, 4), (106, true, 4), (107, true, 4), (110, true, 4), (112, true, 9), (114, true, 24), (115, true, 24), (116, true, 24), (117, true, 24), (118, true, 24), (119, true, 24), (120, true, 24), (121, true, 24), (122, true, 24), (123, true, 18), (124, true, 2), (125, true, 4), (126, true, 4), (127, true, 4), (128, true, 4), (129, true, 4), (130, true, 4), (131, true, 4), (132, true, 4), (133, true, 4), (134, true, 4), (135, true, 4), (136, true, 4), (137, true, 4), (138, true, 4), (139, true, 4), (140, true, 4), (141, true, 4), (142, true, 4), (143, true, 4), (144, true, 4), (145, true, 4), (146, true, 4), (147, true, 4), (148, true, 4), (149, true, 4), (150, true, 4), (151, true, 4), (152, true, 2), (153, true, 2), (154, true, 2), (155, true, 18), (156, true, 20), (157, false, 54), (158, false, 144), (159, true, 20)])
    (bcert := [(614, false, 12), (620, false, 16), (1636, false, 2), (1637, false, 2), (1638, false, 2), (1640, false, 2), (1641, false, 2), (1644, false, 2), (1652, false, 2), (1654, false, 2), (1668, false, 2), (1669, false, 2), (1672, false, 2), (1673, false, 2), (1700, false, 2), (1701, false, 2), (1704, false, 2), (1705, false, 2), (1732, false, 2), (1733, false, 2), (1736, false, 2), (1737, false, 2), (1764, false, 2), (1765, false, 2), (1768, false, 2), (1769, false, 2), (1796, false, 2), (1797, false, 2), (1800, false, 2), (1801, false, 2), (1828, false, 2), (1829, false, 2), (1832, false, 2), (1833, false, 2), (1860, false, 2), (1861, false, 2), (1864, false, 2), (1865, false, 2), (1892, false, 2), (1894, false, 2), (1908, false, 2), (1910, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R511J229t2_sparse19_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J229t2_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(29, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 ++ [⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(29, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J229t2_sparse19)
    (cert := [(0, true, 16), (1, true, 2), (2, true, 18), (3, true, 18), (4, true, 18), (6, true, 18), (7, true, 2), (8, true, 18), (10, true, 18), (13, true, 18), (20, true, 18), (41, true, 2), (42, true, 14), (46, true, 16), (47, true, 16), (48, true, 14), (49, true, 16), (50, true, 14), (53, true, 18), (56, true, 18), (58, true, 18), (60, true, 18), (61, true, 18), (62, true, 36), (64, true, 16), (66, true, 16), (67, true, 16), (68, true, 10), (69, true, 2), (70, true, 2), (71, true, 12), (72, true, 2), (74, true, 4), (75, true, 4), (76, true, 6), (77, true, 12), (78, true, 2), (79, true, 4), (80, true, 4), (81, true, 6), (89, true, 4), (90, true, 10), (91, true, 2), (100, true, 16), (104, true, 16), (108, true, 16), (109, true, 16), (111, true, 7), (113, true, 2), (114, true, 18), (115, true, 18), (116, true, 18), (118, true, 18), (120, true, 18), (121, true, 18), (123, true, 18), (155, true, 18), (156, true, 18), (158, true, 16), (159, false, 132)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R511J229t2_sparse19_subset r hr


end ProofLab.Erdos1011N41
