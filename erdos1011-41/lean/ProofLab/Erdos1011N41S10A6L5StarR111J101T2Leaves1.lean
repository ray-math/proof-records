import ProofLab.Erdos1011N41S10A6L5StarR111J101T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R111J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 111 101 2 ++ [⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 111 101 2 ++ [⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R111J101t2_sparse1)
    (cert := [(0, true, 52), (1, true, 28), (2, true, 8), (3, true, 16), (4, true, 24), (5, true, 52), (6, true, 52), (7, true, 52), (8, true, 30), (9, true, 24), (10, true, 52), (11, true, 52), (12, true, 26), (13, true, 52), (14, true, 30), (15, true, 22), (16, true, 26), (17, true, 52), (18, true, 22), (19, true, 22), (20, true, 52), (21, true, 52), (22, true, 52), (23, true, 26), (24, true, 22), (25, true, 22), (26, true, 52), (27, true, 26), (28, true, 22), (29, true, 22), (30, true, 52), (31, true, 26), (32, true, 44), (33, true, 22), (34, true, 12), (35, true, 52), (36, true, 26), (37, true, 52), (38, true, 26), (39, true, 8), (40, true, 14), (41, true, 8), (42, true, 14), (43, true, 22), (44, true, 14), (45, true, 8), (46, true, 22), (47, true, 22), (48, true, 22), (49, true, 11), (50, true, 28), (51, true, 52), (52, true, 52), (53, true, 52), (54, true, 52), (55, true, 104)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R111J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
