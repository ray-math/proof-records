import ProofLab.Erdos1011N41S9A5L5R509J229T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R509J229t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 509 229 2 ++ [⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 509 229 2 ++ [⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R509J229t2_sparse2)
    (cert := [(0, true, 2), (2, true, 2), (4, true, 2), (5, true, 8), (6, true, 2), (7, true, 2), (20, true, 2), (21, true, 12), (23, true, 10), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 1), (33, true, 2), (35, true, 2), (36, true, 1), (37, true, 5), (38, true, 5), (39, true, 18), (40, true, 2), (42, true, 2), (45, true, 2), (64, true, 5), (81, true, 5), (88, true, 5), (95, true, 5), (96, true, 2), (97, true, 1), (98, true, 2), (99, true, 2), (100, true, 1), (101, true, 2), (104, true, 5), (106, true, 2), (107, true, 2), (110, true, 2), (113, true, 12), (114, true, 2), (120, true, 14), (121, false, 18), (122, false, 10)])
    (bcert := [(108, false, 5), (110, false, 13), (116, false, 5), (118, false, 13), (356, false, 5), (358, false, 13), (364, false, 8), (366, false, 20), (372, false, 8), (374, false, 20)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R509J229t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R509J229t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 509 229 2 ++ [⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(269, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(301, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 509 229 2 ++ [⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(269, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(301, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R509J229t2_sparse2)
    (cert := [(0, true, 2600), (1, true, 218), (2, true, 3276), (3, true, 218), (5, true, 1418), (6, true, 3238), (7, true, 2420), (8, true, 1456), (9, true, 420), (10, true, 1092), (11, true, 364), (12, true, 420), (13, true, 1456), (14, true, 420), (15, true, 728), (16, true, 728), (17, true, 420), (18, true, 280), (19, true, 140), (20, true, 3276), (21, true, 3276), (22, true, 420), (24, true, 3276), (25, true, 2600), (28, true, 638), (31, true, 364), (32, true, 1092), (34, true, 420), (39, true, 31158), (40, true, 3238), (41, true, 1456), (43, true, 600), (44, true, 3238), (46, true, 818), (47, true, 2420), (48, true, 180), (49, true, 1456), (50, true, 1456), (51, true, 600), (52, true, 2056), (53, true, 420), (54, true, 180), (55, true, 180), (56, true, 1456), (57, true, 1456), (58, true, 600), (59, true, 2056), (60, true, 420), (61, true, 180), (62, true, 180), (63, true, 1456), (64, true, 1114), (65, true, 342), (66, true, 80), (67, true, 520), (68, true, 2056), (69, true, 280), (70, true, 140), (71, true, 180), (72, true, 180), (73, true, 1456), (74, true, 1456), (75, true, 600), (76, true, 2056), (77, true, 420), (78, true, 180), (79, true, 180), (80, true, 1456), (81, true, 1456), (82, true, 600), (83, true, 2056), (84, true, 420), (85, true, 180), (86, true, 180), (87, true, 1456), (88, true, 1456), (89, true, 340), (90, true, 260), (91, true, 2056), (92, true, 420), (93, true, 180), (94, true, 180), (95, true, 1456), (102, true, 600), (103, true, 180), (105, true, 1619), (106, true, 2600), (107, true, 2600), (108, true, 4056), (109, true, 4056), (110, true, 4056), (111, true, 3418), (112, true, 4056), (113, true, 4056), (114, true, 1820), (115, true, 420), (116, true, 1456), (117, true, 180), (118, true, 180), (119, true, 180), (120, true, 6552), (121, false, 31158), (122, true, 3276), (124, false, 1456), (126, false, 1456)])
    (bcert := [(118, false, 818), (1126, false, 180), (1134, false, 180), (1142, false, 180), (1158, false, 180), (1190, false, 180), (1222, false, 180), (1254, false, 180), (1286, false, 180), (1318, false, 180), (1350, false, 180), (1382, false, 180), (1390, false, 180), (1398, false, 180), (1414, false, 180), (1446, false, 180), (1478, false, 180), (1510, false, 180), (1542, false, 180), (1574, false, 180), (1606, false, 180)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R509J229t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
