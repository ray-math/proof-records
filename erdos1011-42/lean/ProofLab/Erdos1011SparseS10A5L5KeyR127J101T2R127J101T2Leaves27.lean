import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse27

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse27)
    (cert := [(0, true, 27), (1, true, 27), (2, true, 27), (3, true, 27), (4, true, 27), (5, true, 27), (6, true, 9), (7, true, 9), (8, true, 27), (9, true, 27), (10, true, 9), (11, true, 36), (12, true, 36), (13, true, 27), (14, true, 9), (15, true, 27), (16, true, 9), (17, true, 9), (18, true, 27), (19, true, 27), (20, true, 9), (21, true, 18), (22, true, 18), (23, true, 153), (24, true, 9), (25, true, 135), (26, true, 27), (27, true, 27), (28, true, 297), (29, true, 36), (30, true, 36), (31, true, 36), (32, true, 36), (33, true, 36), (34, true, 36), (35, true, 36), (36, true, 36), (37, true, 36), (38, true, 5), (39, true, 5), (40, true, 26), (41, true, 36), (42, true, 36), (43, true, 36), (44, true, 36), (45, true, 36), (46, true, 5), (47, true, 41), (48, true, 26), (49, true, 36), (50, true, 41), (51, true, 15), (52, true, 1), (53, true, 15), (54, true, 14), (55, true, 41), (56, true, 5), (57, true, 4), (58, true, 72), (59, true, 18), (60, true, 18), (61, true, 36), (62, true, 36), (63, true, 36), (64, true, 36), (65, true, 36), (66, true, 18), (67, true, 27), (68, true, 27), (69, true, 27), (70, true, 27), (71, false, 153), (72, false, 9), (73, true, 27), (74, true, 27), (75, false, 297), (77, false, 135)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t2_sparse27_subset r hr

