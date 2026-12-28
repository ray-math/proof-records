import ProofLab.Erdos1011N41S10A5L5R111J37T2Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R111J37t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 111 37 2 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R111J37t2_sparse8)
    (cert := [(0, true, 22), (1, true, 10), (2, true, 11), (3, true, 11), (4, true, 2), (5, true, 10), (6, true, 11), (7, true, 12), (8, true, 11), (9, true, 22), (10, true, 22), (11, true, 10), (12, true, 22), (13, true, 22), (14, true, 22), (15, true, 2), (16, true, 10), (17, true, 12), (18, true, 22), (19, true, 22), (20, true, 22), (21, true, 22), (22, true, 22), (23, true, 12), (24, true, 10), (25, true, 2), (26, true, 22), (27, true, 22), (28, true, 12), (29, true, 12), (30, true, 22), (31, true, 22), (32, true, 12), (33, true, 10), (34, true, 12), (35, true, 22), (36, true, 22), (37, true, 12), (38, true, 6), (39, true, 6), (40, true, 12), (41, true, 4), (42, true, 8), (43, true, 22), (44, true, 22), (45, true, 22), (46, true, 6), (47, true, 5), (48, true, 22), (49, true, 22), (50, true, 44), (51, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R111J37t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
