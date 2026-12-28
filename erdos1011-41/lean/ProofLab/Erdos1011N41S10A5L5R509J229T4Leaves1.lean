import ProofLab.Erdos1011N41S10A5L5R509J229T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J229t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 4 ++ [⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 4 ++ [⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R509J229t4_sparse1)
    (cert := [(0, true, 15), (1, true, 5), (2, true, 20), (3, true, 5), (4, true, 5), (5, true, 10), (6, true, 20), (7, true, 20), (8, true, 10), (9, true, 5), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 15), (14, true, 5), (15, true, 10), (16, true, 10), (17, true, 20), (18, true, 10), (19, true, 25), (20, true, 10), (21, true, 12), (22, true, 6), (23, true, 12), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 20), (29, true, 5), (30, true, 15), (31, true, 5), (32, true, 5), (33, true, 10), (34, true, 20), (35, true, 5), (36, true, 15), (37, true, 20), (38, true, 10), (39, true, 12), (40, true, 6), (41, true, 12), (42, true, 2), (43, true, 22), (44, true, 20), (45, true, 10), (46, true, 20), (47, true, 5), (48, true, 15), (49, true, 20), (50, true, 25), (51, true, 10), (52, true, 25), (53, true, 20), (55, true, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
