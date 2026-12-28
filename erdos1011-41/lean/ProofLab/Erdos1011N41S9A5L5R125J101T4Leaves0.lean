import ProofLab.Erdos1011N41S9A5L5R125J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 4 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 4 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t4_sparse0)
    (cert := [(0, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 16), (7, true, 3), (9, true, 3), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 88), (15, true, 3), (17, true, 3), (18, true, 24), (21, true, 3), (22, true, 8), (23, true, 8), (24, true, 2), (25, true, 8), (26, true, 1), (27, true, 3), (29, true, 8), (30, true, 5), (31, true, 2), (32, true, 5), (33, true, 7), (35, true, 24), (37, true, 24), (40, true, 24), (43, true, 8), (44, true, 8), (45, true, 8), (46, true, 8), (47, true, 8), (49, true, 8), (51, true, 3), (52, true, 9), (53, true, 8), (54, true, 8), (55, true, 8), (56, true, 8), (57, true, 8), (58, true, 8), (59, false, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R125J101t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 4 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 125 101 4 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R125J101t4_sparse0)
    (cert := [(0, true, 12), (1, true, 10), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 2), (6, true, 8), (7, true, 2), (8, true, 4), (9, true, 6), (11, true, 8), (12, true, 6), (14, true, 12), (15, true, 10), (16, true, 2), (17, true, 8), (19, true, 2), (20, true, 12), (21, true, 10), (22, true, 4), (23, true, 8), (25, true, 12), (27, true, 6), (28, true, 4), (29, true, 12), (33, true, 12), (34, true, 12), (36, true, 2), (38, true, 2), (39, true, 12), (41, true, 6), (42, true, 8), (43, true, 12), (44, true, 2), (47, true, 10), (48, true, 4), (50, true, 3), (51, true, 4), (53, true, 12), (54, true, 12), (55, true, 12), (56, true, 2), (57, true, 12), (58, true, 12), (59, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R125J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
