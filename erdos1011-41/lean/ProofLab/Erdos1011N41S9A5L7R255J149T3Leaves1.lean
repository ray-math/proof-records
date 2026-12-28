import ProofLab.Erdos1011N41S9A5L7R255J149T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R255J149t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 3 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 3 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R255J149t3_sparse1)
    (cert := [(0, true, 64), (1, true, 64), (2, true, 30), (3, true, 52), (4, true, 158), (5, true, 4), (6, true, 12), (7, true, 2), (8, true, 4), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 4), (14, true, 6), (15, true, 4), (16, true, 10), (17, true, 22), (18, true, 54), (19, true, 6), (20, true, 10), (21, true, 12), (23, true, 8), (24, true, 12), (26, true, 52), (27, true, 12), (28, true, 210), (29, true, 12), (30, true, 12), (31, true, 60), (32, true, 12), (33, true, 60), (34, true, 64), (35, true, 56), (36, true, 210), (37, true, 158), (38, true, 56), (39, true, 12), (40, true, 210), (41, true, 12), (42, true, 10), (44, true, 6), (45, true, 8), (46, true, 10), (48, true, 4), (49, true, 8), (50, true, 52), (51, true, 52), (52, true, 52), (53, true, 54), (54, true, 10), (55, true, 12), (56, true, 10), (57, true, 8), (58, true, 4), (59, true, 12), (60, true, 10), (61, true, 12), (62, true, 10), (63, true, 10), (64, true, 6), (65, true, 10), (66, true, 12), (67, true, 105), (69, true, 64), (70, true, 62), (71, true, 62), (72, true, 62), (73, true, 52), (74, true, 6), (75, true, 2), (76, true, 4), (78, true, 76), (79, false, 368)])
    (bcert := [(358, false, 210), (364, false, 210), (366, false, 210), (388, false, 158), (396, false, 150), (398, false, 30), (428, false, 142)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R255J149t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R255J149t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 3 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 255 149 3 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(422, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R255J149t3_sparse1)
    (cert := [(4, true, 2), (22, true, 6), (25, true, 1), (43, true, 1), (47, true, 1), (50, true, 3), (68, true, 1), (80, false, 6)])
    (bcert := [(249, false, 1), (358, false, 1), (364, false, 1), (388, false, 1), (420, false, 1), (504, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R255J149t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
