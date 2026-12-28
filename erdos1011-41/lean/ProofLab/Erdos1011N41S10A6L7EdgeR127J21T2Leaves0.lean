import ProofLab.Erdos1011N41S10A6L7EdgeR127J21T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R127J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 127 21 2 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 127 21 2 ++ [⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R127J21t2_sparse0)
    (cert := [(1, true, 9), (2, true, 9), (3, true, 9), (5, true, 9), (6, true, 9), (9, true, 9), (10, true, 9), (13, true, 9), (14, true, 27), (17, true, 9), (19, true, 9), (20, true, 9), (21, true, 9), (22, true, 207), (26, true, 36), (28, true, 36), (29, true, 10), (30, true, 10), (31, true, 10), (32, true, 4), (34, true, 2), (36, true, 36), (37, true, 9), (38, true, 9), (39, true, 9), (40, true, 9), (41, true, 9), (42, true, 9), (43, true, 9), (44, true, 9), (46, true, 36), (51, true, 72), (52, true, 9), (53, true, 9), (54, true, 9), (55, true, 1), (56, true, 8), (57, true, 10), (58, true, 10), (59, true, 10), (60, true, 6), (61, true, 1), (62, true, 1), (63, true, 18), (64, true, 9), (65, false, 207)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R127J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R127J21t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 127 21 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 127 21 2 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R127J21t2_sparse0)
    (cert := [(0, true, 80), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (7, true, 4), (8, true, 4), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 10), (15, true, 2), (16, true, 2), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 2), (23, true, 84), (24, true, 80), (25, true, 14), (27, true, 14), (29, true, 4), (30, true, 4), (31, true, 4), (33, true, 2), (35, true, 14), (37, true, 4), (38, true, 4), (39, true, 4), (40, true, 2), (42, true, 14), (45, true, 2), (47, true, 4), (48, true, 4), (49, true, 4), (50, true, 28), (52, true, 4), (53, true, 4), (54, true, 4), (56, true, 2), (57, true, 4), (58, true, 4), (59, true, 4), (60, true, 2), (63, true, 7), (65, true, 84), (66, false, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R127J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
