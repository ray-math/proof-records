import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse65

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf65 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse65)
    (cert := [(0, true, 66), (1, true, 66), (2, true, 22), (3, true, 66), (4, true, 22), (5, true, 44), (6, true, 66), (7, true, 66), (8, true, 66), (9, true, 12), (10, true, 6), (11, true, 18), (12, true, 44), (13, true, 22), (14, true, 22), (15, true, 44), (16, true, 18), (17, true, 18), (18, true, 18), (19, true, 6), (20, true, 12), (21, true, 54), (22, true, 30), (23, true, 44), (24, true, 556), (25, true, 18), (26, true, 44), (27, true, 44), (28, true, 44), (29, true, 18), (30, true, 18), (31, true, 18), (32, true, 84), (33, true, 44), (34, true, 44), (35, true, 44), (36, true, 18), (37, true, 18), (38, true, 18), (39, true, 66), (40, true, 66), (41, true, 66), (42, true, 110), (43, true, 66), (44, true, 622), (45, true, 66), (46, true, 84), (47, true, 22), (48, true, 66), (49, true, 22), (50, true, 18), (51, true, 22), (52, true, 22), (53, true, 66), (54, true, 22), (55, true, 22), (56, true, 22), (57, true, 66), (58, true, 22), (59, true, 18), (60, true, 18), (61, true, 84), (62, true, 18), (63, true, 18), (64, true, 84), (65, true, 18), (66, true, 84), (67, true, 42), (68, true, 42), (69, true, 9), (70, true, 2), (71, true, 22), (72, true, 44), (73, true, 556), (74, true, 66), (75, true, 66), (76, true, 66), (77, true, 66), (79, false, 556), (82, false, 18), (83, true, 1044), (84, false, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse65_subset r hr

