import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse48

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf48 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(39, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(17, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(39, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse48)
    (cert := [(0, true, 36), (1, true, 9), (2, true, 36), (3, true, 36), (4, true, 36), (5, true, 27), (6, true, 36), (7, true, 36), (8, true, 36), (9, true, 9), (10, true, 27), (11, true, 9), (12, true, 9), (13, true, 32), (14, true, 4), (15, true, 36), (16, true, 36), (17, true, 9), (18, true, 9), (19, true, 9), (20, true, 9), (21, true, 9), (22, true, 32), (23, true, 4), (24, true, 36), (25, true, 8), (26, true, 4), (27, true, 24), (28, true, 9), (29, true, 9), (30, true, 9), (31, true, 9), (32, true, 36), (33, true, 36), (34, true, 36), (35, true, 9), (36, true, 9), (37, true, 9), (38, true, 9), (39, true, 8), (40, true, 8), (41, true, 16), (42, true, 40), (43, true, 9), (44, true, 72), (45, true, 36), (46, true, 32), (47, true, 40), (48, true, 4), (49, true, 40), (50, true, 9), (51, true, 9), (52, true, 9), (53, true, 9), (54, true, 9), (55, true, 9), (56, true, 9), (57, true, 36), (58, true, 27), (59, true, 36), (60, true, 36), (61, true, 36), (62, true, 36), (63, false, 27), (65, true, 36), (66, true, 36), (73, true, 36), (75, true, 36), (76, false, 243)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse48_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

