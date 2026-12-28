import ProofLab.Erdos1011N41S9A5L7R255J149T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R255J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 3 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 3 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R255J149t3_sparse0)
    (cert := [(10, true, 1), (11, true, 2), (15, true, 2), (23, true, 1), (24, true, 10), (31, true, 2), (48, true, 2), (54, true, 2), (57, true, 1), (59, true, 4), (67, true, 1), (78, true, 1), (81, true, 1), (117, false, 2), (118, false, 1), (119, false, 10)])
    (bcert := [(249, false, 2), (358, false, 1), (364, false, 1), (388, false, 1), (420, false, 1), (504, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R255J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R255J149t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 3 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 3 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R255J149t3_sparse0)
    (cert := [(0, true, 1050), (1, true, 570), (2, true, 1050), (3, true, 810), (4, true, 240), (5, true, 558), (6, true, 810), (7, true, 570), (8, true, 810), (9, true, 810), (10, true, 2987), (12, true, 240), (13, true, 240), (14, true, 252), (15, true, 6334), (16, true, 240), (17, true, 240), (18, true, 240), (19, true, 240), (20, true, 240), (21, true, 480), (22, true, 240), (23, true, 2177), (25, true, 690), (26, true, 395), (27, true, 395), (28, true, 195), (29, true, 25), (30, true, 120), (32, true, 252), (33, true, 395), (34, true, 220), (35, true, 25), (36, true, 195), (37, true, 120), (38, true, 220), (39, true, 395), (40, true, 220), (41, true, 120), (42, true, 145), (43, true, 75), (44, true, 220), (45, true, 120), (46, true, 120), (47, true, 120), (49, true, 252), (50, true, 120), (51, true, 210), (52, true, 30), (53, true, 120), (55, true, 252), (56, true, 120), (58, true, 252), (60, true, 186), (61, true, 66), (62, true, 570), (63, true, 120), (64, true, 240), (65, true, 240), (66, true, 240), (67, true, 317), (68, true, 240), (69, true, 360), (70, true, 240), (71, true, 120), (72, true, 120), (73, true, 120), (74, true, 60), (75, true, 60), (76, true, 90), (77, true, 30), (78, true, 197), (79, true, 77), (80, true, 33), (82, true, 175), (83, true, 810), (84, true, 810), (85, true, 2987), (86, true, 1050), (87, true, 570), (88, true, 120), (89, true, 120), (90, true, 120), (91, true, 120), (92, true, 120), (93, true, 120), (94, true, 120), (95, true, 120), (96, true, 240), (97, true, 120), (98, true, 120), (99, true, 120), (100, true, 240), (101, true, 240), (102, true, 240), (103, true, 240), (104, true, 240), (105, true, 360), (106, true, 240), (107, true, 120), (108, true, 120), (109, true, 120), (110, true, 120), (111, true, 120), (112, true, 120), (113, true, 120), (114, true, 120), (115, true, 120), (116, true, 120), (117, false, 6334), (118, false, 2177), (119, true, 690)])
    (bcert := [(1380, false, 120), (1381, false, 120), (1382, false, 120), (1384, false, 120), (1385, false, 120), (1388, false, 120), (1390, false, 120), (1396, false, 120), (1412, false, 120), (1414, false, 120), (1420, false, 120), (1422, false, 120), (1444, false, 120), (1508, false, 120), (1524, false, 120)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R255J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
