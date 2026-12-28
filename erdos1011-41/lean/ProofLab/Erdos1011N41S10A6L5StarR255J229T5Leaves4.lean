import ProofLab.Erdos1011N41S10A6L5StarR255J229T5Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t5_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 5 ++ [⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 5 ++ [⟨[(600, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t5_sparse4)
    (cert := [(0, true, 70), (1, true, 70), (2, true, 70), (3, true, 70), (4, true, 70), (5, true, 70), (6, true, 70), (7, true, 70), (8, true, 70), (9, true, 35), (10, true, 35), (11, true, 35), (12, true, 60), (13, true, 70), (14, true, 70), (15, true, 70), (16, true, 70), (17, true, 35), (18, true, 35), (19, true, 35), (20, true, 60), (21, true, 42), (22, true, 42), (23, true, 21), (24, true, 35), (25, true, 35), (26, true, 35), (27, true, 70), (28, true, 42), (29, true, 42), (30, true, 21), (31, true, 7), (32, true, 77), (33, true, 60), (34, true, 30), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 60), (39, true, 10), (40, true, 40), (41, true, 10), (42, true, 60), (43, true, 30), (44, true, 5), (45, true, 70), (46, true, 70), (47, true, 70), (48, true, 70), (49, true, 70), (50, true, 70), (51, true, 280)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R255J229t5_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
