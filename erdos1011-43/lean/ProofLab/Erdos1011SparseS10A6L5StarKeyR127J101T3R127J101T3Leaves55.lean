import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse55

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf55 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse55)
    (cert := [(0, true, 112), (1, true, 112), (2, true, 112), (3, true, 112), (4, true, 112), (5, true, 112), (6, true, 112), (7, true, 112), (8, true, 88), (9, true, 112), (10, true, 16), (11, true, 32), (12, true, 48), (13, true, 63), (14, true, 63), (15, true, 63), (16, true, 16), (17, true, 32), (18, true, 48), (19, true, 48), (20, true, 48), (21, true, 48), (22, true, 112), (23, true, 704), (24, true, 112), (25, true, 112), (26, true, 816), (27, true, 928), (28, true, 816), (29, true, 48), (30, true, 63), (31, true, 63), (32, true, 63), (33, true, 48), (34, true, 48), (35, true, 48), (36, true, 48), (37, true, 160), (38, true, 63), (39, true, 49), (40, true, 14), (41, true, 28), (42, true, 35), (43, true, 48), (44, true, 48), (45, true, 48), (46, true, 48), (47, true, 160), (48, true, 49), (49, true, 112), (50, true, 14), (51, true, 48), (52, true, 35), (53, true, 7), (54, true, 98), (55, true, 35), (56, true, 14), (57, true, 49), (58, true, 84), (59, true, 42), (60, true, 14), (61, true, 48), (62, true, 48), (63, true, 160), (64, true, 48), (65, true, 48), (66, true, 160), (67, true, 24), (68, true, 24), (69, true, 160), (70, true, 160), (71, true, 7), (72, true, 24), (73, true, 25), (74, true, 112), (75, true, 928), (76, true, 816), (77, true, 112), (78, false, 704), (80, true, 1040), (81, false, 816), (82, true, 928)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse55_subset r hr

