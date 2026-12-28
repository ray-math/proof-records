import ProofLab.Erdos1011N41S9A5L7R503J405T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R503J405t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 503 405 2 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 503 405 2 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R503J405t2_sparse1)
    (cert := [(0, true, 180), (2, true, 193), (3, true, 73), (5, true, 86), (7, true, 103), (8, true, 13), (10, true, 139), (15, true, 146), (16, true, 114), (17, true, 157), (18, true, 4), (20, true, 30), (21, true, 336), (24, true, 13), (25, true, 90), (27, true, 13), (30, true, 13), (31, true, 36), (33, true, 30), (34, true, 73), (35, true, 73), (36, true, 12), (37, true, 12), (38, true, 30), (39, true, 13), (40, true, 30), (41, true, 60), (42, true, 13), (45, true, 13), (46, true, 36), (47, true, 30), (48, true, 12), (49, true, 12), (50, true, 30), (51, true, 146), (53, true, 13), (54, true, 90), (57, true, 21), (58, true, 47), (59, true, 18), (61, true, 47), (63, true, 23), (65, true, 16), (66, true, 36), (70, true, 30), (71, true, 12), (72, true, 12), (73, true, 30), (74, true, 73), (75, true, 73), (77, true, 180), (78, true, 180), (79, true, 180), (80, true, 193), (81, true, 193), (82, true, 193), (83, true, 193), (84, true, 47), (85, true, 60), (86, true, 12), (88, true, 54), (89, true, 13), (90, true, 36), (91, true, 13), (92, true, 36), (93, true, 13), (94, true, 36), (95, true, 18), (96, true, 54), (97, true, 36), (98, true, 13), (100, true, 146), (101, false, 336)])
    (bcert := [(102, false, 73), (110, false, 219), (132, false, 73), (134, false, 43), (140, false, 80), (142, false, 292), (164, false, 73), (172, false, 105), (174, false, 131), (1132, false, 54), (1133, false, 54), (1134, false, 54), (1164, false, 54), (1166, false, 54), (1196, false, 54), (1198, false, 54), (1260, false, 54), (1261, false, 41), (1262, false, 18), (1388, false, 54), (1389, false, 41), (1390, false, 18), (1516, false, 54), (1517, false, 41), (1518, false, 18)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R503J405t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R503J405t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 503 405 2 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 503 405 2 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R503J405t2_sparse1)
    (cert := [(0, true, 105), (1, true, 65), (2, true, 118), (3, true, 78), (4, true, 65), (5, true, 1), (6, true, 77), (7, true, 26), (9, true, 13), (10, true, 79), (11, true, 14), (12, true, 28), (13, true, 52), (14, true, 12), (15, true, 26), (16, true, 79), (18, true, 79), (19, true, 13), (22, true, 65), (23, true, 13), (26, true, 40), (27, true, 13), (28, true, 14), (29, true, 27), (32, true, 27), (34, true, 78), (35, true, 78), (39, true, 13), (40, true, 40), (43, true, 13), (44, true, 14), (45, true, 27), (46, true, 27), (51, true, 66), (52, true, 13), (55, true, 15), (56, true, 25), (58, true, 26), (60, true, 14), (61, true, 11), (62, true, 12), (64, true, 17), (67, true, 10), (68, true, 10), (69, true, 7), (74, true, 13), (75, true, 13), (76, true, 20), (77, true, 40), (78, true, 105), (79, true, 105), (80, true, 118), (81, true, 118), (82, true, 118), (83, true, 118), (84, true, 52), (85, true, 65), (87, true, 14), (88, true, 13), (89, true, 13), (90, true, 13), (91, true, 13), (92, true, 13), (93, true, 13), (94, true, 13), (96, true, 13), (97, true, 13), (98, true, 13), (100, true, 156), (101, true, 65)])
    (bcert := [(102, false, 13), (110, false, 2), (132, false, 13), (164, false, 13), (1132, false, 13), (1133, false, 13), (1134, false, 13), (1164, false, 13), (1166, false, 13), (1196, false, 13), (1198, false, 13), (1260, false, 13), (1388, false, 13), (1516, false, 13)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R503J405t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
