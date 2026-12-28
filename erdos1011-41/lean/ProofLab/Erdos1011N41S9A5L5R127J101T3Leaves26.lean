import ProofLab.Erdos1011N41S9A5L5R127J101T3Sparse26

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t3_leaf52 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t3_sparse26)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 30), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 15), (7, true, 15), (8, true, 15), (9, true, 30), (10, true, 30), (11, true, 30), (12, true, 20), (13, true, 15), (14, true, 15), (15, true, 30), (16, true, 30), (17, true, 15), (18, true, 20), (19, true, 18), (20, true, 18), (21, true, 9), (22, true, 15), (23, true, 15), (24, true, 15), (25, true, 30), (26, true, 18), (27, true, 18), (28, true, 9), (29, true, 3), (30, true, 33), (31, true, 20), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 20), (37, true, 5), (38, true, 10), (39, true, 30), (40, true, 30), (41, true, 30), (42, true, 30), (43, true, 90), (44, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t3_sparse26_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
