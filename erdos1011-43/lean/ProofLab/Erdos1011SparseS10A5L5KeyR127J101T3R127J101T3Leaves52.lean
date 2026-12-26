import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse52

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf52 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse52)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 18), (7, true, 144), (8, true, 162), (9, true, 198), (10, true, 198), (11, true, 198), (12, true, 162), (13, true, 162), (14, true, 162), (15, true, 162), (16, true, 162), (17, true, 198), (18, true, 176), (19, true, 22), (20, true, 198), (21, true, 126), (22, true, 36), (23, true, 72), (24, true, 18), (25, true, 72), (26, true, 162), (27, true, 36), (28, true, 54), (29, true, 72), (30, true, 198), (31, true, 198), (32, true, 198), (33, true, 162), (34, true, 36), (35, true, 126), (36, true, 162), (37, true, 162), (38, true, 22), (39, true, 22), (40, true, 220), (41, true, 22), (42, true, 110), (43, true, 162), (44, true, 44), (45, true, 22), (46, true, 220), (47, true, 110), (48, true, 22), (49, true, 220), (50, true, 396), (51, true, 198), (52, true, 162), (53, true, 162), (54, true, 162), (55, true, 36), (56, true, 126), (57, true, 162), (58, true, 63), (59, true, 36), (60, true, 198), (61, true, 198), (62, true, 198), (63, true, 198), (64, true, 198), (66, true, 198), (67, false, 396), (68, true, 198), (69, false, 1422)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse52_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

