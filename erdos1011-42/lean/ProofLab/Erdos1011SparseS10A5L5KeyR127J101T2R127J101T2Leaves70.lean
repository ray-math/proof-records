import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse70

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf70 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse70)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 2), (8, true, 12), (9, true, 6), (10, true, 2), (11, true, 12), (12, true, 6), (13, true, 22), (14, true, 22), (15, true, 22), (16, true, 18), (17, true, 2), (18, true, 20), (19, true, 10), (20, true, 10), (21, true, 4), (22, true, 16), (23, true, 22), (24, true, 178), (25, true, 88), (26, true, 22), (27, true, 20), (28, true, 22), (29, true, 22), (30, true, 22), (31, true, 20), (32, true, 20), (33, true, 20), (34, true, 20), (35, true, 22), (36, true, 22), (37, true, 66), (38, true, 20), (39, true, 20), (40, true, 20), (41, true, 20), (42, true, 22), (43, true, 22), (44, true, 22), (45, true, 20), (46, true, 22), (47, true, 22), (48, true, 22), (49, true, 44), (50, true, 22), (51, true, 20), (52, true, 20), (53, true, 20), (54, true, 20), (55, true, 2), (56, true, 16), (57, true, 2), (58, true, 9), (59, true, 2), (60, true, 22), (61, true, 22), (62, true, 22), (63, true, 22), (64, true, 22), (66, false, 178), (67, true, 88), (70, true, 22), (71, true, 22), (73, false, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t2_sparse70_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

