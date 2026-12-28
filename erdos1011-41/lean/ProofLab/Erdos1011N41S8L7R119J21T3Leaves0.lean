import ProofLab.Erdos1011N41S8L7R119J21T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R119J21t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 3 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 3 ++ [⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R119J21t3_sparse0)
    (cert := [(0, true, 36), (1, true, 9), (2, true, 9), (3, true, 16), (4, true, 5), (5, true, 18), (8, true, 27), (9, true, 13), (10, true, 5), (11, true, 25), (12, true, 27), (13, true, 27), (14, true, 4), (15, true, 11), (16, true, 11), (18, true, 11), (20, true, 11), (21, true, 18), (22, true, 16), (23, true, 17), (24, true, 9), (25, true, 13), (27, true, 150), (29, true, 18), (30, true, 18), (31, true, 18), (33, true, 33), (34, true, 18), (36, true, 22), (38, true, 11), (41, true, 7), (42, true, 1), (43, true, 25), (44, true, 22), (48, true, 11), (49, true, 27), (50, true, 18), (53, true, 9), (54, true, 9), (55, false, 161)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R119J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R119J21t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R119J21t3_sparse0)
    (cert := [(0, true, 26), (3, true, 23), (6, true, 26), (7, true, 21), (8, true, 26), (11, true, 23), (14, true, 6), (15, true, 3), (16, true, 3), (17, true, 109), (19, true, 26), (20, true, 3), (23, true, 9), (24, true, 2), (25, true, 2), (26, true, 2), (28, true, 24), (32, true, 9), (35, true, 6), (37, true, 104), (39, true, 2), (40, true, 24), (43, true, 11), (44, true, 8), (45, true, 24), (46, true, 26), (47, true, 24), (48, true, 3), (49, true, 26), (51, true, 2), (52, true, 24), (55, true, 21), (56, false, 107), (57, false, 109)])
    (bcert := [(172, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R119J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
