import ProofLab.Erdos1011N41S9A5L7R247J149T3Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t3_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t3_sparse10)
    (cert := [(0, true, 560), (1, true, 699), (2, true, 202), (3, true, 448), (4, true, 650), (5, true, 643), (6, true, 650), (7, true, 7), (8, true, 146), (9, true, 7), (10, true, 28), (11, true, 7), (12, true, 118), (13, true, 56), (14, true, 146), (15, true, 56), (16, true, 110), (17, true, 36), (18, true, 28), (19, true, 10), (20, true, 72), (21, true, 92), (22, true, 28), (23, true, 56), (24, true, 594), (25, true, 594), (26, true, 28), (27, true, 28), (28, true, 56), (29, true, 504), (30, true, 7), (31, true, 650), (32, true, 118), (33, true, 455), (34, true, 174), (35, true, 7), (36, true, 146), (37, true, 146), (38, true, 455), (39, true, 174), (40, true, 14), (41, true, 7), (42, true, 504), (43, true, 42), (44, true, 497), (45, true, 490), (46, true, 615), (47, true, 14), (48, true, 650), (49, true, 118), (50, true, 28), (51, true, 448), (52, true, 146), (53, true, 28), (54, true, 10), (55, true, 136), (56, true, 28), (57, true, 174), (58, true, 28), (59, true, 28), (60, true, 28), (61, true, 28), (62, true, 28), (63, true, 7), (64, true, 217), (65, true, 504), (66, true, 560), (67, true, 706), (68, true, 650), (69, true, 448), (70, true, 118), (71, true, 28), (72, true, 28), (73, true, 28), (74, true, 56), (75, true, 28), (76, true, 28), (77, true, 28), (78, true, 28), (79, true, 28), (80, true, 56), (81, true, 28), (82, true, 28), (83, true, 28), (84, true, 28), (85, true, 28), (86, true, 56), (87, true, 28), (88, true, 28), (89, true, 28), (90, true, 28), (91, true, 28), (92, true, 28), (93, true, 28), (94, true, 28), (95, true, 28), (96, true, 28), (98, true, 1188), (99, true, 1147), (100, true, 650), (101, true, 174), (102, true, 504), (103, true, 650), (104, true, 546)])
    (bcert := [(1132, false, 28), (1133, false, 28), (1134, false, 28), (1164, false, 28), (1166, false, 28), (1196, false, 28), (1198, false, 28), (1260, false, 28), (1262, false, 28), (1380, false, 28), (1381, false, 28), (1382, false, 28), (1384, false, 28), (1385, false, 28), (1388, false, 28), (1390, false, 28), (1396, false, 28), (1412, false, 28), (1444, false, 28), (1460, false, 28), (1508, false, 28), (1509, false, 28), (1510, false, 28), (1512, false, 28), (1513, false, 28), (1516, false, 28), (1518, false, 28)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t3_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
