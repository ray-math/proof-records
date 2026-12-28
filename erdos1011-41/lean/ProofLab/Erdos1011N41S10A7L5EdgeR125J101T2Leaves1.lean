import ProofLab.Erdos1011N41S10A7L5EdgeR125J101T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R125J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 125 101 2 ++ [⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 125 101 2 ++ [⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R125J101t2_sparse1)
    (cert := [(0, true, 80), (1, true, 80), (2, true, 30), (3, true, 80), (4, true, 80), (5, true, 80), (6, true, 80), (7, true, 80), (8, true, 80), (9, true, 80), (10, true, 80), (11, true, 80), (12, true, 80), (13, true, 80), (14, true, 80), (15, true, 80), (16, true, 16), (17, true, 32), (18, true, 32), (19, true, 16), (20, true, 50), (21, true, 80), (22, true, 80), (23, true, 48), (24, true, 48), (25, true, 20), (26, true, 30), (27, true, 48), (28, true, 32), (29, true, 16), (30, true, 20), (31, true, 30), (32, true, 48), (33, true, 32), (34, true, 16), (35, true, 80), (36, true, 48), (37, true, 48), (38, true, 80), (39, true, 50), (40, true, 50), (41, true, 50), (42, true, 50), (43, true, 50), (44, true, 10), (45, true, 10), (46, true, 30), (47, true, 80), (48, true, 17), (49, true, 7), (50, true, 16), (51, true, 80), (52, true, 80), (53, true, 50), (54, true, 80), (55, true, 80), (56, true, 160)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R125J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
