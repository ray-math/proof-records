import ProofLab.Erdos1011N41S10A6L7EdgeR127J21T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R127J21t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 127 21 3 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 127 21 3 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R127J21t3_sparse0)
    (cert := [(0, true, 9), (1, true, 9), (2, true, 9), (3, true, 9), (4, true, 9), (5, true, 9), (6, true, 9), (7, true, 9), (8, true, 27), (12, true, 9), (13, true, 9), (14, true, 9), (15, true, 9), (16, true, 207), (19, true, 36), (22, true, 36), (23, true, 10), (24, true, 10), (25, true, 10), (26, true, 4), (27, true, 2), (29, true, 36), (30, true, 9), (31, true, 9), (32, true, 9), (33, true, 9), (34, true, 9), (35, true, 9), (36, true, 9), (37, true, 9), (39, true, 36), (44, true, 72), (47, true, 9), (48, true, 9), (49, true, 9), (50, true, 1), (51, true, 8), (52, true, 10), (53, true, 10), (54, true, 10), (55, true, 6), (56, true, 1), (57, true, 1), (58, true, 18), (60, true, 9), (61, false, 207)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R127J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R127J21t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 127 21 3 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 127 21 3 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R127J21t3_sparse0)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 28), (9, true, 14), (10, true, 14), (11, true, 14), (13, true, 2), (15, true, 8), (17, true, 14), (18, true, 4), (20, true, 6), (21, true, 10), (23, true, 14), (24, true, 14), (25, true, 14), (28, true, 10), (30, true, 14), (31, true, 14), (32, true, 14), (34, true, 10), (38, true, 10), (40, true, 14), (41, true, 4), (42, true, 2), (43, true, 4), (45, true, 14), (46, true, 14), (47, true, 14), (48, true, 14), (49, true, 14), (52, true, 14), (53, true, 14), (54, true, 14), (58, true, 5), (59, true, 16), (60, true, 14), (61, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R127J21t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
