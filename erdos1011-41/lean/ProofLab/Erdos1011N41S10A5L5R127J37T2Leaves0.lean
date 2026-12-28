import ProofLab.Erdos1011N41S10A5L5R127J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J37t2_sparse0)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 1), (5, true, 1), (6, true, 2), (7, true, 1), (8, true, 2), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 4), (15, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (21, true, 1), (22, true, 1), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 38), (28, true, 7), (30, true, 1), (31, true, 1), (32, true, 1), (34, true, 1), (35, true, 7), (36, true, 1), (37, true, 1), (39, true, 1), (40, true, 7), (41, true, 1), (42, true, 2), (43, true, 2), (44, true, 2), (46, true, 1), (47, true, 7), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (55, true, 1), (56, true, 7), (58, true, 6), (61, true, 1), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 1), (66, true, 2), (67, true, 2), (68, true, 2), (69, false, 38), (70, false, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 37 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J37t2_sparse0)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 11), (5, true, 11), (6, true, 22), (7, true, 11), (8, true, 22), (9, true, 11), (10, true, 11), (11, true, 11), (12, true, 11), (13, true, 11), (14, true, 44), (15, true, 2), (16, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (22, true, 20), (23, true, 16), (24, true, 14), (25, true, 18), (27, true, 328), (29, true, 22), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (35, true, 68), (36, true, 2), (37, true, 2), (38, true, 2), (40, true, 68), (41, true, 2), (42, true, 22), (43, true, 22), (44, true, 22), (45, true, 2), (47, true, 68), (48, true, 22), (49, true, 22), (50, true, 22), (51, true, 22), (52, true, 22), (53, true, 22), (54, true, 2), (56, true, 68), (57, true, 4), (59, true, 22), (60, true, 20), (61, true, 22), (62, true, 22), (63, true, 22), (64, true, 22), (65, true, 2), (66, true, 31), (67, true, 22), (68, true, 22), (69, false, 328), (70, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R127J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
