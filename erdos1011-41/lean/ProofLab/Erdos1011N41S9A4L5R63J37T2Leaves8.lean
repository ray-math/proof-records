import ProofLab.Erdos1011N41S9A4L5R63J37T2Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R63J37t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(310, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 63 37 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(548, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(310, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R63J37t2_sparse8)
    (cert := [(0, true, 52), (1, true, 12), (2, true, 16), (3, true, 36), (4, true, 137), (5, true, 45), (6, true, 40), (7, true, 52), (8, true, 52), (9, true, 40), (10, true, 7), (11, true, 52), (12, true, 85), (13, true, 156), (14, true, 12), (15, true, 12), (16, true, 52), (17, true, 12), (18, true, 52), (19, true, 208), (20, true, 208), (21, true, 208), (22, true, 293), (23, true, 241), (24, true, 12), (25, true, 12), (26, true, 52), (27, true, 12), (28, true, 52), (29, true, 12), (30, true, 52), (31, true, 52), (32, true, 12), (33, true, 12), (34, true, 52), (35, true, 12), (36, true, 52), (37, true, 52), (38, true, 4), (39, true, 8), (40, true, 12), (41, true, 293), (42, true, 293), (43, true, 293), (44, true, 12), (45, true, 104), (46, true, 12), (47, true, 69), (48, true, 9), (49, true, 26), (50, true, 104), (51, true, 4), (52, true, 8), (53, true, 12), (54, true, 14), (55, true, 40), (56, true, 52), (57, true, 52), (58, true, 52), (59, true, 879), (60, true, 364), (61, true, 742)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R63J37t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
