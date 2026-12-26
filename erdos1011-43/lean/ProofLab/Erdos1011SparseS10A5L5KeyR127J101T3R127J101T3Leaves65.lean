import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse65

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf65 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse65)
    (cert := [(0, true, 198), (1, true, 198), (2, true, 198), (3, true, 198), (4, true, 198), (5, true, 198), (6, true, 198), (7, true, 162), (8, true, 162), (9, true, 198), (10, true, 132), (11, true, 66), (12, true, 198), (13, true, 162), (14, true, 90), (15, true, 72), (16, true, 162), (17, true, 162), (18, true, 162), (19, true, 22), (20, true, 176), (21, true, 198), (22, true, 198), (23, true, 126), (24, true, 36), (25, true, 144), (26, true, 18), (27, true, 162), (28, true, 162), (29, true, 198), (30, true, 88), (31, true, 22), (32, true, 88), (33, true, 198), (34, true, 162), (35, true, 36), (36, true, 126), (37, true, 162), (38, true, 162), (39, true, 22), (40, true, 220), (41, true, 154), (42, true, 162), (43, true, 220), (44, true, 44), (45, true, 132), (46, true, 22), (47, true, 220), (48, true, 396), (49, true, 198), (50, true, 162), (51, true, 162), (52, true, 108), (53, true, 54), (54, true, 72), (55, true, 36), (56, true, 18), (57, true, 36), (58, true, 162), (59, true, 63), (60, true, 36), (61, true, 198), (62, true, 198), (63, true, 198), (64, true, 198), (65, true, 198), (67, false, 594), (69, true, 198), (70, false, 1422)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l5_R127J101t3_sparse65_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

