import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse37

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse37)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 198), (7, true, 144), (8, true, 144), (9, true, 198), (10, true, 132), (11, true, 66), (12, true, 198), (13, true, 126), (14, true, 18), (15, true, 54), (16, true, 90), (17, true, 144), (18, true, 90), (19, true, 54), (20, true, 144), (21, true, 22), (22, true, 176), (23, true, 198), (24, true, 198), (25, true, 144), (26, true, 126), (27, true, 18), (28, true, 144), (29, true, 144), (30, true, 198), (31, true, 88), (32, true, 22), (33, true, 88), (34, true, 198), (35, true, 144), (36, true, 54), (37, true, 90), (38, true, 144), (39, true, 144), (40, true, 22), (41, true, 220), (42, true, 154), (43, true, 72), (44, true, 72), (45, true, 220), (46, true, 44), (47, true, 132), (48, true, 22), (49, true, 220), (50, true, 396), (51, true, 198), (52, true, 144), (53, true, 144), (54, true, 144), (55, true, 108), (56, true, 36), (57, true, 144), (58, true, 45), (59, true, 54), (60, true, 198), (61, true, 198), (62, true, 198), (63, true, 198), (66, true, 198), (67, true, 198), (68, false, 396), (69, false, 1242)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse37_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

