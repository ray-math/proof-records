import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T2R127J101T2Sparse85

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t2_leaf85 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t2_sparse85)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 42), (3, true, 294), (4, true, 42), (5, true, 42), (6, true, 42), (7, true, 42), (8, true, 42), (9, true, 16), (10, true, 16), (11, true, 42), (12, true, 42), (13, true, 42), (14, true, 8), (15, true, 8), (16, true, 16), (17, true, 2), (18, true, 14), (19, true, 6), (20, true, 10), (21, true, 42), (22, true, 42), (23, true, 294), (24, true, 16), (25, true, 168), (26, true, 294), (27, true, 42), (28, true, 252), (29, true, 42), (30, true, 12), (31, true, 4), (32, true, 16), (33, true, 16), (34, true, 6), (35, true, 10), (36, true, 42), (37, true, 42), (38, true, 42), (39, true, 16), (40, true, 16), (41, true, 16), (42, true, 2), (43, true, 14), (44, true, 294), (45, true, 84), (46, true, 16), (47, true, 84), (48, true, 42), (49, true, 42), (50, true, 42), (51, true, 42), (52, true, 16), (53, true, 16), (54, true, 16), (55, true, 16), (56, true, 4), (57, true, 12), (58, true, 16), (59, true, 5), (60, true, 42), (61, true, 42), (62, true, 42), (63, true, 42), (64, true, 42), (66, true, 42), (67, true, 420), (69, false, 252), (71, true, 294), (72, true, 294)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t2_sparse85_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

