import ProofLab.Erdos1011N41S10A5L7R511J405T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R511J405t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R511J405t3_sparse0)
    (cert := [(1, true, 1), (2, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (9, true, 1), (10, true, 1), (11, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (17, true, 3), (18, true, 1), (19, true, 1), (21, true, 1), (22, true, 1), (23, true, 15), (25, true, 4), (26, true, 4), (27, true, 4), (28, true, 4), (30, true, 4), (31, true, 1), (32, true, 3), (33, true, 3), (35, true, 4), (36, true, 3), (37, true, 4), (38, true, 4), (39, true, 3), (40, true, 1), (41, true, 4), (42, true, 4), (43, true, 1), (44, true, 2), (45, true, 1), (46, true, 4), (48, true, 4), (51, true, 4), (53, true, 4), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 1), (60, true, 2), (68, false, 15)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R511J405t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R511J405t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 511 405 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R511J405t3_sparse0)
    (cert := [(0, true, 5), (1, true, 20), (3, true, 20), (5, true, 20), (6, true, 20), (7, true, 20), (8, true, 5), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 20), (14, true, 20), (15, true, 20), (16, true, 5), (20, true, 5), (22, true, 15), (24, true, 25), (25, true, 20), (26, true, 20), (27, true, 20), (28, true, 20), (29, true, 12), (30, true, 8), (31, true, 12), (32, true, 8), (34, true, 4), (35, true, 8), (36, true, 8), (37, true, 20), (38, true, 20), (39, true, 20), (41, true, 8), (42, true, 4), (43, true, 8), (44, true, 8), (45, true, 8), (47, true, 20), (49, true, 15), (50, true, 5), (52, true, 20), (54, true, 5), (55, true, 15), (56, true, 10), (58, true, 10), (60, true, 10), (61, true, 25), (62, true, 5), (63, true, 25), (64, true, 25), (65, true, 5), (66, true, 5), (67, true, 10), (68, true, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R511J405t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
