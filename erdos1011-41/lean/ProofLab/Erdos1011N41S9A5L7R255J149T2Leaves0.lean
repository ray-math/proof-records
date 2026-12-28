import ProofLab.Erdos1011N41S9A5L7R255J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R255J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 2 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 2 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R255J149t2_sparse0)
    (cert := [(0, true, 8), (1, true, 3), (2, true, 51), (3, true, 51), (4, true, 49), (5, true, 288), (6, true, 19), (7, true, 6), (8, true, 19), (9, true, 6), (10, true, 72), (11, true, 66), (12, true, 72), (13, true, 85), (14, true, 53), (16, true, 19), (17, true, 19), (18, true, 19), (19, true, 12), (20, true, 12), (21, true, 12), (22, true, 12), (23, true, 1821), (24, true, 72), (26, true, 72), (27, true, 13), (28, true, 40), (29, true, 348), (31, true, 72), (32, true, 13), (33, true, 40), (34, true, 19), (35, true, 40), (36, true, 13), (37, true, 40), (38, true, 79), (39, true, 40), (40, true, 40), (41, true, 20), (42, true, 20), (43, true, 348), (45, true, 19), (46, true, 348), (47, true, 38), (48, true, 73), (49, true, 85), (50, true, 79), (51, true, 73), (52, true, 696), (54, true, 19), (55, true, 60), (56, true, 128), (57, true, 22), (58, true, 3), (59, true, 15), (60, true, 4), (61, true, 6), (62, true, 6), (63, true, 6), (64, true, 6), (65, true, 79), (67, true, 36), (68, true, 79), (69, true, 20), (70, true, 154), (71, true, 60), (72, true, 13), (73, true, 6), (74, true, 6), (75, true, 6), (76, true, 6), (77, true, 6), (78, true, 6), (79, true, 6), (80, true, 6), (81, true, 6), (82, true, 6), (83, true, 6), (84, true, 6), (85, true, 6), (87, false, 1821)])
    (bcert := [(358, false, 122), (364, false, 122), (388, false, 122), (420, false, 115), (1380, false, 6), (1381, false, 6), (1382, false, 6), (1384, false, 6), (1388, false, 6), (1390, false, 6), (1396, false, 6), (1398, false, 6), (1400, false, 6), (1412, false, 6), (1414, false, 6), (1420, false, 6), (1422, false, 6), (1444, false, 6), (1446, false, 6), (1452, false, 6), (1454, false, 6), (1508, false, 6), (1512, false, 6), (1524, false, 6), (1528, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R255J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R255J149t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 2 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 2 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R255J149t2_sparse0)
    (cert := [(5, true, 2), (15, true, 1), (25, true, 11), (30, true, 2), (44, true, 2), (48, true, 2), (53, true, 4), (58, true, 1), (66, true, 1), (70, true, 1), (86, false, 1), (88, false, 11)])
    (bcert := [(249, false, 2), (358, false, 1), (364, false, 1), (388, false, 1), (420, false, 1), (501, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R255J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
