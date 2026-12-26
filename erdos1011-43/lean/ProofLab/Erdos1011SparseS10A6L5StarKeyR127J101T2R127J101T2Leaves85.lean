import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse85

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf85 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse85)
    (cert := [(0, true, 48), (1, true, 48), (2, true, 48), (3, true, 48), (4, true, 48), (5, true, 48), (6, true, 48), (7, true, 48), (8, true, 48), (9, true, 14), (10, true, 14), (11, true, 48), (12, true, 48), (13, true, 48), (14, true, 14), (15, true, 14), (16, true, 14), (17, true, 14), (18, true, 34), (19, true, 20), (20, true, 8), (21, true, 48), (22, true, 48), (23, true, 48), (24, true, 618), (25, true, 450), (26, true, 48), (27, true, 48), (28, true, 14), (29, true, 48), (30, true, 48), (31, true, 72), (32, true, 14), (33, true, 120), (34, true, 14), (35, true, 14), (36, true, 14), (37, true, 62), (38, true, 48), (39, true, 48), (40, true, 48), (41, true, 14), (42, true, 14), (43, true, 14), (44, true, 14), (45, true, 62), (46, true, 48), (47, true, 48), (48, true, 14), (49, true, 96), (50, true, 48), (51, true, 72), (52, true, 24), (53, true, 48), (54, true, 14), (55, true, 14), (56, true, 62), (57, true, 14), (58, true, 14), (59, true, 62), (60, true, 34), (61, true, 6), (62, true, 22), (63, true, 62), (64, true, 7), (65, true, 17), (66, true, 48), (67, true, 48), (68, true, 498), (69, true, 48), (70, true, 48), (72, true, 666), (73, false, 450), (74, true, 48), (75, false, 120), (76, true, 48), (77, true, 96), (78, false, 14), (79, false, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse85_subset r hr

