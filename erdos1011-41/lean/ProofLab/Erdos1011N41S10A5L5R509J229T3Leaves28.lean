import ProofLab.Erdos1011N41S10A5L5R509J229T3Sparse28

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J229t3_leaf56 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R509J229t3_sparse28)
    (cert := [(0, true, 10), (1, true, 30), (2, true, 30), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 30), (8, true, 30), (9, true, 30), (10, true, 20), (11, true, 15), (12, true, 15), (13, true, 10), (14, true, 20), (15, true, 15), (16, true, 50), (17, true, 15), (18, true, 18), (19, true, 9), (20, true, 18), (21, true, 15), (22, true, 15), (23, true, 15), (24, true, 15), (25, true, 30), (26, true, 10), (27, true, 20), (28, true, 30), (29, true, 30), (30, true, 30), (31, true, 10), (32, true, 20), (33, true, 15), (34, true, 18), (35, true, 9), (36, true, 18), (37, true, 30), (38, true, 50), (39, true, 3), (40, true, 33), (41, true, 30), (42, true, 15), (43, true, 50), (44, true, 20), (45, true, 20), (46, true, 50), (47, true, 50), (48, true, 50), (49, true, 20), (50, true, 50), (51, true, 30), (52, true, 50), (53, true, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse28_subset r hr


end ProofLab.Erdos1011N41
