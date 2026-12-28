import ProofLab.Erdos1011N41S9A5L7R247J149T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t3_sparse0)
    (cert := [(1, true, 10), (2, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 110), (9, true, 13), (10, true, 13), (11, true, 10), (12, true, 3), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 1), (21, true, 2), (23, true, 10), (28, true, 10), (30, true, 13), (31, true, 10), (32, true, 289), (33, true, 3), (35, true, 183), (36, true, 7), (37, true, 116), (38, true, 3), (47, true, 13), (48, true, 3), (49, true, 13), (50, true, 13), (51, true, 13), (52, true, 13), (53, true, 13), (54, true, 13), (55, true, 13), (56, true, 13), (57, true, 3), (58, true, 3), (59, true, 2), (60, true, 1), (61, true, 3), (62, true, 60), (67, true, 3), (68, false, 349)])
    (bcert := [(110, false, 47), (140, false, 47), (172, false, 50), (358, false, 50), (366, false, 180), (388, false, 60), (396, false, 170), (398, false, 97)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t3_sparse0)
    (cert := [(0, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 4), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (22, true, 30), (24, true, 2), (25, true, 2), (26, true, 6), (27, true, 2), (28, true, 2), (29, true, 2), (34, true, 2), (35, true, 2), (39, true, 6), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 6), (44, true, 2), (45, true, 2), (46, true, 2), (50, true, 12), (63, true, 3), (64, true, 2), (65, true, 2), (66, true, 2), (71, false, 2), (72, false, 30)])
    (bcert := [(366, false, 2), (428, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
