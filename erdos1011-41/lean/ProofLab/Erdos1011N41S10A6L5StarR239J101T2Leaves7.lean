import ProofLab.Erdos1011N41S10A6L5StarR239J101T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R239J101t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 ++ [⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 239 101 2 ++ [⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7)
    (cert := [(0, true, 234), (1, true, 117), (2, true, 117), (3, true, 117), (4, true, 234), (5, true, 234), (6, true, 234), (7, true, 117), (8, true, 234), (9, true, 234), (10, true, 26), (11, true, 208), (12, true, 18), (13, true, 54), (14, true, 72), (15, true, 52), (16, true, 182), (17, true, 234), (18, true, 234), (19, true, 234), (20, true, 234), (21, true, 234), (22, true, 234), (23, true, 72), (24, true, 72), (25, true, 130), (26, true, 104), (27, true, 234), (28, true, 234), (29, true, 26), (30, true, 260), (31, true, 182), (32, true, 72), (33, true, 72), (34, true, 72), (35, true, 72), (36, true, 72), (37, true, 72), (38, true, 162), (39, true, 144), (40, true, 72), (41, true, 36), (42, true, 162), (43, true, 18), (44, true, 90), (45, true, 78), (46, true, 156), (47, true, 260), (48, true, 130), (49, true, 78), (50, true, 26), (51, true, 260), (52, true, 36), (53, true, 81), (54, true, 234), (55, true, 234), (56, true, 234), (57, true, 234), (58, true, 468), (59, true, 234), (60, true, 468)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R239J101t2_sparse7_subset r hr


end ProofLab.Erdos1011N41
