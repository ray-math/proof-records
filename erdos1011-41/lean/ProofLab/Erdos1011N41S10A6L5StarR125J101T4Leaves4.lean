import ProofLab.Erdos1011N41S10A6L5StarR125J101T4Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t4_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 4 ++ [⟨[(654, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 4 ++ [⟨[(654, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t4_sparse4)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 9), (8, true, 9), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 9), (15, true, 9), (16, true, 10), (17, true, 9), (18, true, 7), (19, true, 1), (20, true, 1), (21, true, 10), (22, true, 9), (23, true, 1), (24, true, 3), (25, true, 1), (26, true, 1), (27, true, 1), (28, true, 2), (29, true, 10), (30, true, 9), (31, true, 10), (32, true, 1), (33, true, 8), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 10), (39, true, 4), (40, true, 1), (41, true, 10), (42, true, 10), (43, true, 10), (44, true, 10), (45, true, 10), (46, true, 10), (47, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R125J101t4_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
