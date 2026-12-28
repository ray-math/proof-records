import ProofLab.Erdos1011N41S8L5R125J101T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 5 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 5 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t5_sparse0)
    (cert := [(0, true, 6), (4, true, 26), (5, true, 6), (6, true, 6), (7, true, 4), (8, true, 6), (9, true, 20), (10, true, 6), (11, true, 4), (12, true, 48), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 6), (18, true, 10), (20, true, 10), (22, true, 10), (24, true, 6), (25, true, 4), (26, true, 6), (28, true, 4), (29, true, 20), (33, true, 6), (34, true, 4), (35, true, 6), (36, true, 2), (37, true, 2), (39, true, 10), (40, true, 10), (41, true, 5), (44, true, 6), (45, true, 2), (46, true, 26), (47, true, 6), (48, true, 6), (49, false, 20), (50, false, 48)])
    (bcert := [(110, false, 10), (118, false, 4), (236, false, 4), (238, false, 8), (244, false, 4), (246, false, 20)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t5_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 5 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 5 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t5_sparse0)
    (cert := [(0, true, 4), (1, true, 6), (2, true, 6), (3, true, 2), (4, true, 14), (5, true, 10), (6, true, 10), (8, true, 10), (9, true, 4), (10, true, 4), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (19, true, 4), (21, true, 4), (23, true, 4), (24, true, 4), (27, true, 4), (30, true, 6), (31, true, 2), (32, true, 6), (33, true, 4), (35, true, 4), (38, true, 4), (40, true, 4), (41, true, 2), (42, true, 3), (43, true, 6), (44, true, 4), (45, true, 8), (46, true, 14), (47, true, 10), (48, true, 10), (49, false, 4), (50, true, 10)])
    (bcert := [(110, false, 10), (246, false, 20)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
