import ProofLab.Erdos1011N41S8L5R255J229T1Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R255J229t1_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 255 229 1 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 255 229 1 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R255J229t1_sparse1)
    (cert := [(0, true, 16), (1, true, 14), (2, true, 14), (3, true, 12), (4, true, 2), (5, true, 14), (6, true, 16), (7, true, 2), (8, true, 14), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 14), (15, true, 14), (16, true, 10), (17, true, 6), (18, true, 10), (19, true, 4), (20, true, 2), (21, true, 12), (22, true, 7), (23, true, 16), (24, true, 16), (25, true, 16), (26, true, 16), (27, true, 16), (28, true, 16), (29, true, 16), (30, true, 16), (31, true, 2), (32, true, 14), (33, true, 2), (34, true, 14)])
    (bcert := [(102, false, 14), (108, false, 14), (110, false, 14), (116, false, 14), (118, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R255J229t1_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
