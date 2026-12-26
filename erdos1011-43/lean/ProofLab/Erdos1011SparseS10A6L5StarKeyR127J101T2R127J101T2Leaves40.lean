import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse40

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse40)
    (cert := [(0, true, 98), (1, true, 98), (2, true, 98), (3, true, 98), (4, true, 98), (5, true, 98), (6, true, 98), (7, true, 98), (8, true, 98), (9, true, 28), (10, true, 826), (11, true, 98), (12, true, 98), (13, true, 38), (14, true, 38), (15, true, 84), (16, true, 42), (17, true, 126), (18, true, 98), (19, true, 28), (20, true, 38), (21, true, 38), (22, true, 38), (23, true, 38), (24, true, 22), (25, true, 22), (26, true, 22), (27, true, 98), (28, true, 3206), (29, true, 1162), (30, true, 826), (31, true, 826), (32, true, 1218), (33, true, 38), (34, true, 126), (35, true, 126), (36, true, 42), (37, true, 84), (38, true, 38), (39, true, 38), (40, true, 728), (41, true, 38), (42, true, 38), (43, true, 164), (44, true, 56), (45, true, 70), (46, true, 98), (47, true, 28), (48, true, 70), (49, true, 56), (50, true, 38), (51, true, 38), (52, true, 38), (53, true, 38), (54, true, 164), (55, true, 252), (56, true, 38), (57, true, 252), (58, true, 126), (59, true, 252), (60, true, 14), (61, true, 112), (62, true, 38), (63, true, 38), (64, true, 164), (65, true, 38), (66, true, 38), (67, true, 164), (68, true, 38), (69, true, 60), (70, true, 104), (71, true, 164), (72, true, 38), (73, true, 25), (74, true, 98), (75, true, 98), (76, true, 1260), (77, true, 1316), (78, true, 98), (79, true, 3206), (81, false, 1162), (82, true, 1652), (83, false, 1218), (84, false, 728)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse40_subset r hr

