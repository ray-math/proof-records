import ProofLab.Erdos1011N41S9A5L5R127J101T4Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t4_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t4_sparse7)
    (cert := [(0, true, 10), (1, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 5), (8, true, 5), (9, true, 5), (10, true, 10), (14, true, 10), (15, true, 20), (16, true, 20), (17, true, 10), (19, true, 5), (20, true, 5), (21, true, 5), (22, true, 10), (24, true, 6), (25, true, 6), (26, true, 3), (27, true, 5), (28, true, 5), (29, true, 5), (30, true, 10), (32, true, 6), (33, true, 6), (34, true, 3), (35, true, 1), (36, true, 11), (37, true, 10), (38, true, 10), (39, true, 10), (41, true, 10), (42, true, 5), (43, true, 20), (44, true, 10), (45, true, 10), (46, true, 20), (47, true, 10), (48, false, 10), (49, true, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t4_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t4_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 4 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t4_sparse7)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 1), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 1), (8, true, 1), (9, true, 1), (11, true, 4), (12, true, 2), (13, true, 2), (18, true, 2), (19, true, 1), (20, true, 1), (21, true, 1), (22, true, 2), (23, true, 2), (25, true, 1), (26, true, 2), (27, true, 1), (28, true, 1), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 1), (33, true, 1), (34, true, 1), (36, true, 2), (37, true, 2), (38, true, 2), (40, true, 2), (41, true, 2), (42, true, 1), (43, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 8), (49, false, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t4_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
