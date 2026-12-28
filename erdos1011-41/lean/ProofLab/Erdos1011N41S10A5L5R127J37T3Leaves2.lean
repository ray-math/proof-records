import ProofLab.Erdos1011N41S10A5L5R127J37T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J37t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J37t3_sparse2)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 12), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 12), (10, true, 12), (11, true, 2), (12, true, 7), (13, true, 7), (14, true, 7), (15, true, 10), (16, true, 7), (17, true, 12), (18, true, 12), (19, true, 12), (20, true, 12), (21, true, 12), (22, true, 7), (23, true, 5), (24, true, 2), (25, true, 7), (26, true, 10), (27, true, 2), (28, true, 5), (29, true, 5), (30, true, 2), (31, true, 7), (32, true, 2), (33, true, 5), (34, true, 10), (35, true, 7), (36, true, 12), (37, true, 3), (38, true, 6), (39, true, 8), (40, true, 2), (41, true, 12), (42, true, 3), (43, true, 6), (44, true, 5), (45, true, 10), (46, true, 6), (47, true, 4), (48, true, 2), (49, true, 4), (50, true, 2), (51, true, 8), (52, true, 3), (53, true, 12), (54, true, 6), (55, true, 5), (56, true, 2), (57, true, 12), (58, true, 12), (59, true, 12), (60, true, 12), (61, true, 12), (62, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J37t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
