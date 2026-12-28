import ProofLab.Erdos1011N41S10A5L5R127J37T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J37t3_sparse0)
    (cert := [(0, true, 5), (1, true, 12), (3, true, 7), (4, true, 7), (5, true, 5), (6, true, 8), (7, true, 6), (10, true, 6), (11, true, 12), (12, true, 6), (13, true, 7), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 1), (18, true, 36), (19, true, 12), (20, true, 12), (22, true, 12), (23, true, 12), (24, true, 180), (27, true, 48), (29, true, 48), (31, true, 13), (32, true, 13), (33, true, 13), (35, true, 9), (36, true, 48), (38, true, 13), (39, true, 13), (40, true, 13), (41, true, 1), (42, true, 4), (43, true, 4), (44, true, 12), (45, true, 12), (46, true, 12), (47, true, 12), (51, true, 48), (54, true, 12), (55, true, 12), (56, true, 12), (57, true, 12), (58, true, 13), (59, true, 13), (60, true, 13), (61, true, 9), (62, true, 24), (63, true, 12), (65, false, 180)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J37t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J37t3_sparse0)
    (cert := [(2, true, 4), (3, true, 4), (4, true, 4), (8, true, 4), (9, true, 4), (11, true, 4), (12, true, 4), (13, true, 4), (16, true, 4), (18, true, 10), (19, true, 2), (21, true, 4), (22, true, 4), (23, true, 4), (25, true, 4), (26, true, 56), (28, true, 14), (30, true, 14), (31, true, 4), (32, true, 4), (34, true, 4), (35, true, 2), (37, true, 14), (38, true, 4), (39, true, 4), (40, true, 4), (42, true, 2), (44, true, 4), (45, true, 4), (46, true, 4), (48, true, 2), (49, true, 2), (50, true, 4), (52, true, 4), (53, true, 4), (55, true, 14), (58, true, 4), (59, true, 4), (60, true, 4), (61, true, 2), (62, true, 7), (64, true, 4), (65, true, 4), (66, false, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
