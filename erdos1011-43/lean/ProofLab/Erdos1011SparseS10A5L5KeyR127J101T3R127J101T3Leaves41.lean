import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse41)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 54), (7, true, 54), (8, true, 126), (9, true, 126), (10, true, 126), (11, true, 54), (12, true, 36), (13, true, 18), (14, true, 54), (15, true, 54), (16, true, 18), (17, true, 36), (18, true, 126), (19, true, 14), (20, true, 112), (21, true, 126), (22, true, 54), (23, true, 54), (24, true, 36), (25, true, 18), (26, true, 18), (27, true, 18), (28, true, 18), (29, true, 42), (30, true, 84), (31, true, 70), (32, true, 56), (33, true, 126), (34, true, 54), (35, true, 54), (36, true, 36), (37, true, 18), (38, true, 54), (39, true, 140), (40, true, 98), (41, true, 14), (42, true, 54), (43, true, 70), (44, true, 28), (45, true, 14), (46, true, 140), (47, true, 14), (48, true, 140), (49, true, 252), (50, true, 126), (51, true, 36), (52, true, 18), (53, true, 54), (54, true, 54), (55, true, 54), (56, true, 54), (57, true, 54), (58, true, 9), (59, true, 126), (60, true, 126), (61, true, 126), (62, true, 126), (63, true, 126), (66, true, 126), (67, true, 126), (69, true, 126), (71, false, 378)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse41_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

