import ProofLab.Erdos1011N41S10A5L5R127J37T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J37t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J37t4_sparse0)
    (cert := [(0, true, 5), (1, true, 12), (2, true, 7), (3, true, 7), (4, true, 5), (5, true, 8), (6, true, 6), (7, true, 6), (8, true, 12), (9, true, 6), (10, true, 7), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 1), (15, true, 36), (19, true, 12), (20, true, 12), (21, true, 12), (22, true, 12), (25, true, 180), (30, true, 48), (40, true, 48), (45, true, 13), (46, true, 13), (47, true, 13), (48, true, 9), (50, true, 48), (52, true, 13), (53, true, 13), (54, true, 13), (55, true, 1), (56, true, 4), (57, true, 4), (58, true, 12), (59, true, 12), (60, true, 12), (61, true, 12), (63, true, 48), (65, true, 12), (66, true, 12), (67, true, 12), (68, true, 12), (69, true, 13), (70, true, 13), (71, true, 13), (72, true, 9), (74, true, 24), (75, true, 12), (76, false, 180)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J37t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J37t4_sparse0)
    (cert := [(0, true, 24), (1, true, 48), (2, true, 24), (3, true, 24), (4, true, 24), (5, true, 24), (6, true, 24), (7, true, 24), (8, true, 48), (9, true, 24), (10, true, 24), (11, true, 24), (12, true, 24), (13, true, 24), (15, true, 16), (16, true, 29), (17, true, 29), (18, true, 29), (21, true, 32), (23, true, 32), (24, true, 29), (26, true, 48), (27, true, 29), (28, true, 29), (29, true, 29), (31, true, 16), (32, true, 48), (33, true, 29), (34, true, 10), (35, true, 19), (36, true, 10), (37, true, 19), (38, true, 10), (39, true, 19), (41, true, 16), (42, true, 48), (43, true, 10), (44, true, 19), (45, true, 48), (46, true, 9), (48, true, 36), (49, true, 48), (51, true, 16), (52, true, 19), (53, true, 38), (55, true, 12), (56, true, 12), (57, true, 12), (58, true, 48), (59, true, 9), (61, true, 36), (62, true, 48), (64, true, 16), (65, true, 32), (66, true, 32), (69, true, 48), (70, true, 9), (72, true, 36), (73, true, 29), (74, true, 3), (75, true, 48), (76, true, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
