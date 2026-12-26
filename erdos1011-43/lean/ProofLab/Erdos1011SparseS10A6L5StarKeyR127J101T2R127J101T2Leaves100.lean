import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse100

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf100 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse100)
    (cert := [(0, true, 234), (1, true, 234), (2, true, 234), (3, true, 234), (4, true, 234), (5, true, 234), (6, true, 234), (7, true, 234), (8, true, 72), (9, true, 72), (10, true, 234), (11, true, 208), (12, true, 26), (13, true, 234), (14, true, 72), (15, true, 72), (16, true, 72), (17, true, 72), (18, true, 36), (19, true, 18), (20, true, 18), (21, true, 234), (22, true, 2484), (23, true, 234), (24, true, 2718), (25, true, 234), (26, true, 72), (27, true, 208), (28, true, 26), (29, true, 234), (30, true, 72), (31, true, 72), (32, true, 72), (33, true, 72), (34, true, 306), (35, true, 234), (36, true, 234), (37, true, 72), (38, true, 72), (39, true, 72), (40, true, 72), (41, true, 306), (42, true, 52), (43, true, 260), (44, true, 26), (45, true, 130), (46, true, 72), (47, true, 52), (48, true, 26), (49, true, 130), (50, true, 260), (51, true, 26), (52, true, 260), (53, true, 234), (54, true, 234), (55, true, 234), (56, true, 72), (57, true, 72), (58, true, 306), (59, true, 72), (60, true, 72), (61, true, 54), (62, true, 162), (63, true, 90), (64, true, 72), (65, true, 306), (66, true, 306), (67, true, 36), (68, true, 81), (69, true, 2718), (70, true, 234), (71, true, 234), (72, true, 234), (74, true, 234), (75, true, 2952), (76, false, 2484), (78, false, 234), (79, false, 234)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse100_subset r hr

