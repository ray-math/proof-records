import ProofLab.Erdos1011N41S10A6L5StarR239J229T2Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J229t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2 ++ [⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 229 2 ++ [⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R239J229t2_sparse8)
    (cert := [(0, true, 286), (1, true, 286), (2, true, 286), (3, true, 286), (4, true, 286), (5, true, 286), (6, true, 286), (7, true, 286), (8, true, 286), (9, true, 110), (10, true, 176), (11, true, 286), (12, true, 26), (13, true, 26), (14, true, 26), (15, true, 26), (16, true, 286), (17, true, 132), (18, true, 132), (19, true, 26), (20, true, 26), (21, true, 26), (22, true, 286), (23, true, 286), (24, true, 260), (25, true, 286), (26, true, 110), (27, true, 22), (28, true, 132), (29, true, 234), (30, true, 78), (31, true, 208), (32, true, 104), (33, true, 52), (34, true, 234), (35, true, 260), (36, true, 104), (37, true, 66), (38, true, 66), (39, true, 132), (40, true, 22), (41, true, 110), (42, true, 88), (43, true, 44), (44, true, 132), (45, true, 132), (46, true, 132), (47, true, 132), (48, true, 22), (49, true, 110), (50, true, 26), (51, true, 15), (52, true, 102), (53, true, 286), (54, true, 286), (55, true, 286), (56, true, 286), (57, true, 286), (58, true, 286), (59, true, 832)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R239J229t2_sparse8_subset r hr


end ProofLab.Erdos1011N41
