import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse11

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse11)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 10), (7, true, 12), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 12), (12, true, 12), (13, true, 2), (14, true, 2), (15, true, 12), (16, true, 12), (17, true, 12), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 10), (23, true, 4), (24, true, 12), (25, true, 102), (26, true, 2), (27, true, 47), (28, true, 12), (29, true, 12), (30, true, 12), (31, true, 24), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 14), (37, true, 12), (38, true, 12), (39, true, 12), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 14), (45, true, 35), (46, true, 12), (47, true, 11), (48, true, 13), (49, true, 2), (50, true, 24), (51, true, 12), (52, true, 24), (53, true, 12), (54, true, 2), (55, true, 2), (56, true, 4), (57, true, 10), (58, true, 2), (59, true, 2), (60, true, 14), (61, true, 2), (62, true, 14), (63, true, 14), (64, true, 2), (65, true, 4), (66, true, 12), (67, true, 12), (68, true, 12), (69, true, 12), (70, true, 12), (71, false, 102), (72, true, 47), (73, true, 36), (75, false, 12), (76, false, 59)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse11_subset r hr

