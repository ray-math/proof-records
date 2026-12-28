import ProofLab.Erdos1011N41S10A6L7EdgeR191J149T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R191J149t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 4 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 191 149 4 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R191J149t4_sparse1)
    (cert := [(0, true, 72), (1, true, 72), (2, true, 72), (3, true, 36), (4, true, 36), (5, true, 72), (6, true, 72), (7, true, 72), (8, true, 72), (9, true, 72), (10, true, 72), (11, true, 36), (12, true, 72), (13, true, 72), (14, true, 72), (15, true, 72), (16, true, 64), (17, true, 8), (18, true, 6), (19, true, 72), (20, true, 72), (21, true, 48), (22, true, 24), (23, true, 16), (24, true, 56), (25, true, 6), (26, true, 6), (27, true, 72), (28, true, 72), (29, true, 6), (30, true, 36), (31, true, 36), (32, true, 80), (33, true, 8), (34, true, 32), (35, true, 24), (36, true, 8), (37, true, 80), (38, true, 56), (39, true, 8), (40, true, 80), (41, true, 6), (42, true, 6), (43, true, 6), (44, true, 6), (45, true, 18), (46, true, 60), (47, true, 6), (48, true, 6), (49, true, 66), (50, true, 12), (51, true, 3), (52, true, 33), (53, true, 72), (54, true, 36), (55, true, 138)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R191J149t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
