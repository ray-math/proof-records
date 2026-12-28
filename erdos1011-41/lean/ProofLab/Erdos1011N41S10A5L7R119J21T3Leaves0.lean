import ProofLab.Erdos1011N41S10A5L7R119J21T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R119J21t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R119J21t3_sparse0)
    (cert := [(0, true, 5), (3, true, 5), (4, true, 5), (5, true, 5), (6, true, 5), (8, true, 5), (9, true, 5), (10, true, 5), (14, true, 5), (15, true, 17), (16, true, 5), (17, true, 5), (18, true, 2), (19, true, 5), (20, true, 5), (21, true, 110), (24, true, 22), (26, true, 22), (28, true, 22), (30, true, 5), (32, true, 17), (34, true, 5), (35, true, 5), (36, true, 5), (37, true, 5), (39, true, 1), (40, true, 1), (41, true, 22), (45, true, 3), (46, true, 5), (47, true, 5), (48, true, 5), (49, true, 4), (50, true, 5), (52, true, 5), (53, true, 5), (54, true, 5), (55, true, 2), (57, true, 5), (58, true, 5), (59, true, 5), (60, true, 5), (61, true, 2), (62, true, 11), (64, true, 5), (65, true, 5), (66, false, 110)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R119J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R119J21t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R119J21t3_sparse0)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (5, true, 1), (6, true, 1), (7, true, 1), (9, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 3), (16, true, 1), (18, true, 1), (19, true, 1), (22, true, 1), (23, true, 14), (25, true, 3), (27, true, 3), (29, true, 3), (30, true, 1), (31, true, 1), (33, true, 1), (34, true, 1), (35, true, 1), (38, true, 1), (39, true, 1), (42, true, 1), (43, true, 1), (44, true, 1), (46, true, 3), (51, true, 1), (52, true, 1), (53, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 1), (60, true, 1), (62, true, 1), (63, true, 1), (65, true, 1), (66, true, 1), (67, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R119J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
