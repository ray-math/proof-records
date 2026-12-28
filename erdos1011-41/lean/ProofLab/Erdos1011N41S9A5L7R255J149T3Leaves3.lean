import ProofLab.Erdos1011N41S9A5L7R255J149T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R255J149t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R255J149t3_sparse3)
    (cert := [(1, true, 28), (2, true, 648), (3, true, 162), (6, true, 1170), (7, true, 1142), (11, true, 810), (12, true, 1170), (13, true, 990), (14, true, 1170), (15, true, 810), (16, true, 990), (18, true, 180), (19, true, 180), (20, true, 180), (21, true, 342), (27, true, 2402), (28, true, 1592), (29, true, 180), (30, true, 3752), (32, true, 360), (33, true, 360), (34, true, 360), (35, true, 360), (37, true, 900), (38, true, 530), (39, true, 530), (41, true, 250), (42, true, 90), (44, true, 342), (45, true, 530), (47, true, 80), (48, true, 170), (49, true, 90), (50, true, 180), (52, true, 210), (53, true, 40), (56, true, 250), (57, true, 530), (59, true, 250), (61, true, 250), (63, true, 130), (65, true, 120), (66, true, 180), (68, true, 342), (70, true, 342), (71, true, 180), (73, true, 342), (77, true, 468), (78, true, 468), (79, true, 216), (80, true, 180), (81, true, 242), (82, true, 90), (83, true, 270), (84, true, 90), (85, true, 270), (86, true, 270), (87, true, 90), (88, true, 270), (89, true, 152), (90, true, 62), (91, true, 63), (92, true, 280), (93, true, 828), (94, true, 1170), (95, true, 2582), (96, true, 990), (97, true, 810), (98, true, 90), (99, true, 90), (100, true, 90), (101, true, 180), (102, true, 180), (103, true, 180), (104, true, 180), (105, true, 180), (106, true, 90), (107, true, 270), (108, true, 90), (109, true, 270), (110, true, 270), (111, true, 90), (112, true, 270), (113, true, 90), (114, true, 90), (115, true, 90), (116, true, 90), (117, true, 90), (118, true, 2402), (119, false, 1772), (120, false, 3752), (121, true, 900)])
    (bcert := [(1380, false, 90), (1381, false, 90), (1382, false, 90), (1384, false, 90), (1388, false, 90), (1390, false, 90), (1396, false, 90), (1400, false, 90), (1412, false, 90), (1414, false, 90), (1420, false, 90), (1422, false, 90), (1444, false, 90), (1508, false, 90), (1509, false, 90)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R255J149t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R255J149t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R255J149t3_sparse3)
    (cert := [(0, true, 2), (4, true, 16), (5, true, 18), (8, true, 2), (9, true, 2), (10, true, 16), (13, true, 18), (16, true, 18), (17, true, 124), (21, true, 18), (22, true, 18), (23, true, 2), (24, true, 18), (25, true, 7), (26, true, 2), (27, true, 18), (31, true, 18), (36, true, 384), (38, true, 18), (39, true, 18), (40, true, 12), (43, true, 65), (45, true, 18), (46, true, 12), (51, true, 12), (54, true, 6), (55, true, 6), (57, true, 18), (58, true, 12), (60, true, 12), (62, true, 6), (64, true, 6), (67, true, 65), (69, true, 65), (72, true, 11), (73, true, 18), (74, true, 18), (75, true, 18), (76, true, 207), (91, true, 6), (92, true, 65), (118, true, 18), (120, true, 18), (121, false, 384)])
    (bcert := [(358, false, 59), (364, false, 59), (388, false, 59), (420, false, 59)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R255J149t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
