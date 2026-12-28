import ProofLab.Erdos1011N41S10A4L5R253J101T3Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R253J101t3_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 3 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(438, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 253 101 3 ++ [⟨[(436, (1 : Int))], none, some (0 : Int)⟩, ⟨[(438, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R253J101t3_sparse7)
    (cert := [(0, true, 72), (1, true, 72), (2, true, 72), (3, true, 153), (4, true, 63), (5, true, 72), (6, true, 9), (7, true, 36), (8, true, 36), (9, true, 36), (10, true, 72), (11, true, 36), (12, true, 81), (13, true, 32), (14, true, 72), (15, true, 72), (16, true, 32), (17, true, 32), (18, true, 72), (19, true, 72), (20, true, 153), (21, true, 72), (22, true, 72), (23, true, 8), (24, true, 24), (25, true, 32), (26, true, 32), (27, true, 72), (28, true, 72), (29, true, 72), (30, true, 16), (31, true, 16), (32, true, 32), (33, true, 32), (34, true, 8), (35, true, 24), (36, true, 32), (37, true, 18), (38, true, 36), (39, true, 18), (40, true, 8), (41, true, 24), (42, true, 72), (43, true, 54), (44, true, 81), (45, true, 9), (46, true, 72), (47, true, 63), (48, true, 81), (49, true, 32), (50, true, 32), (51, true, 16), (52, true, 16), (53, true, 24), (54, true, 8), (55, true, 32), (56, true, 32), (57, true, 32), (58, true, 72), (59, true, 81), (60, true, 63), (61, true, 16), (62, true, 20), (63, true, 40), (64, true, 72), (65, true, 72), (66, true, 72), (67, true, 72), (69, true, 441)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R253J101t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
