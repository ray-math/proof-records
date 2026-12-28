import ProofLab.Erdos1011N41S10A5L5R511J229T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R511J229t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R511J229t3_sparse0)
    (cert := [(0, true, 1), (1, true, 2), (4, true, 2), (6, true, 2), (8, true, 1), (9, true, 2), (10, true, 2), (11, true, 1), (12, true, 1), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 1), (19, true, 6), (20, true, 2), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 2), (26, true, 30), (28, true, 8), (29, true, 8), (30, true, 8), (32, true, 8), (33, true, 8), (34, true, 8), (36, true, 8), (38, true, 8), (40, true, 8), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 8), (47, true, 8), (48, true, 8), (49, true, 6), (51, true, 6), (53, true, 8), (54, true, 8), (55, true, 8), (56, true, 2), (57, true, 8), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 4), (66, true, 1), (69, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R511J229t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R511J229t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R511J229t3_sparse0)
    (cert := [(0, true, 10), (1, true, 20), (2, true, 20), (3, true, 5), (5, true, 5), (6, true, 5), (7, true, 5), (8, true, 10), (9, true, 20), (10, true, 20), (11, true, 15), (13, true, 20), (14, true, 20), (15, true, 20), (17, true, 15), (18, true, 5), (22, true, 10), (25, true, 10), (27, true, 25), (28, true, 20), (29, true, 20), (30, true, 18), (31, true, 2), (32, true, 20), (33, true, 20), (35, true, 20), (37, true, 20), (39, true, 20), (41, true, 20), (42, true, 5), (43, true, 5), (44, true, 5), (45, true, 5), (46, true, 20), (47, true, 20), (48, true, 20), (49, true, 2), (50, true, 4), (51, true, 8), (52, true, 2), (53, true, 8), (54, true, 20), (55, true, 6), (56, true, 6), (57, true, 8), (59, true, 6), (60, true, 6), (61, true, 10), (62, true, 10), (63, true, 20), (64, true, 5), (65, true, 15), (66, true, 25), (67, true, 25), (68, true, 20), (69, true, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R511J229t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
