import ProofLab.Erdos1011N41S9A4L5R125J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R125J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 125 101 3 ++ [⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 125 101 3 ++ [⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R125J101t3_sparse0)
    (cert := [(0, true, 16), (1, true, 16), (2, true, 16), (3, true, 16), (4, true, 16), (5, true, 14), (6, true, 12), (7, true, 8), (8, true, 4), (9, true, 4), (10, true, 10), (11, true, 92), (14, true, 14), (16, true, 14), (17, true, 4), (18, true, 10), (20, true, 14), (21, true, 12), (22, true, 12), (23, true, 4), (24, true, 10), (25, true, 12), (26, true, 2), (27, true, 14), (28, true, 2), (29, true, 12), (30, true, 14), (31, true, 2), (32, true, 12), (34, true, 12), (35, true, 4), (36, true, 4), (37, true, 4), (38, true, 16), (39, true, 12), (40, true, 4), (41, true, 4), (42, true, 4), (43, true, 16), (44, true, 14), (45, true, 14), (46, true, 6), (47, true, 6), (48, true, 2), (49, true, 14), (52, true, 14), (54, true, 14), (56, true, 14), (57, true, 5), (59, true, 2), (60, true, 1), (61, true, 16), (62, true, 16), (63, true, 16), (64, true, 16), (65, true, 2), (66, true, 16), (67, false, 92)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R125J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R125J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 125 101 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 125 101 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R125J101t3_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 4), (4, true, 4), (5, true, 2), (6, true, 3), (7, true, 2), (8, true, 1), (10, true, 2), (12, true, 4), (13, true, 2), (15, true, 2), (17, true, 2), (19, true, 2), (21, true, 3), (22, true, 3), (23, true, 2), (25, true, 2), (27, true, 2), (28, true, 2), (30, true, 2), (33, true, 2), (34, true, 3), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 4), (39, true, 3), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 4), (44, true, 2), (45, true, 2), (47, true, 2), (50, true, 2), (51, true, 2), (53, true, 2), (55, true, 2), (58, true, 1), (59, true, 1), (61, true, 4), (62, true, 4), (63, true, 4), (64, true, 4), (65, true, 2), (66, true, 4), (67, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R125J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
