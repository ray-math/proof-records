import ProofLab.Erdos1011N41S10A6L5StarR125J101T3Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 3 ++ [⟨[(654, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 3 ++ [⟨[(654, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t3_sparse6)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (3, true, 20), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 18), (8, true, 18), (9, true, 20), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 20), (14, true, 18), (15, true, 18), (16, true, 20), (17, true, 18), (18, true, 8), (19, true, 10), (20, true, 20), (21, true, 18), (22, true, 2), (23, true, 10), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 20), (28, true, 18), (29, true, 12), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 20), (34, true, 20), (35, true, 20), (36, true, 20), (37, true, 20), (38, true, 20), (39, true, 9), (40, true, 1), (41, true, 20), (42, true, 20), (43, true, 20), (44, true, 20), (45, true, 20), (46, true, 20), (47, true, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
