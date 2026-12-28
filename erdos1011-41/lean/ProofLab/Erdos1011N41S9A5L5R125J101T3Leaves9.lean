import ProofLab.Erdos1011N41S9A5L5R125J101T3Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t3_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t3_sparse9)
    (cert := [(0, true, 398), (1, true, 348), (2, true, 6), (3, true, 44), (4, true, 50), (5, true, 50), (6, true, 50), (7, true, 12), (8, true, 330), (9, true, 342), (10, true, 50), (11, true, 50), (12, true, 50), (13, true, 50), (14, true, 50), (15, true, 50), (16, true, 290), (18, true, 4), (19, true, 46), (25, true, 348), (26, true, 348), (27, true, 348), (28, true, 348), (29, true, 348), (30, true, 50), (31, true, 336), (32, true, 6), (33, true, 342), (34, true, 50), (35, true, 50), (36, true, 50), (37, true, 50), (38, true, 48), (39, true, 2), (40, true, 50), (41, true, 290), (42, true, 50), (43, true, 50), (44, true, 50), (45, true, 342), (46, true, 50), (47, true, 398), (48, true, 162), (49, true, 18), (50, true, 112), (51, true, 56), (52, true, 286), (53, true, 56), (54, true, 236), (55, true, 398), (56, true, 290), (57, true, 50), (58, true, 50), (59, true, 50), (60, true, 58), (61, true, 232), (62, true, 50), (63, true, 50), (64, true, 50), (65, true, 116), (66, true, 174), (67, true, 242), (68, true, 48), (69, true, 58), (70, true, 58), (71, true, 174), (72, true, 50), (73, true, 145), (74, true, 26), (75, true, 3), (76, true, 398), (77, true, 398), (78, true, 398), (79, true, 398), (80, true, 398), (81, true, 348), (82, true, 50), (83, false, 50), (84, false, 50), (85, true, 1740)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t3_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t3_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 3 ++ [⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(334, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t3_sparse9)
    (cert := [(17, true, 1), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (80, true, 1), (83, false, 1), (84, true, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t3_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
