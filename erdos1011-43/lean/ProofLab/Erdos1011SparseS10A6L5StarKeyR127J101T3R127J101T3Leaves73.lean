import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse73

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf73 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse73)
    (cert := [(0, true, 250), (1, true, 26), (2, true, 26), (3, true, 26), (4, true, 26), (5, true, 26), (6, true, 26), (7, true, 26), (8, true, 12), (9, true, 14), (10, true, 8), (11, true, 8), (12, true, 26), (13, true, 26), (14, true, 26), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 8), (19, true, 10), (20, true, 10), (21, true, 14), (22, true, 250), (23, true, 250), (24, true, 224), (25, true, 8), (26, true, 26), (27, true, 26), (28, true, 26), (29, true, 104), (30, true, 26), (31, true, 104), (32, true, 8), (33, true, 8), (34, true, 8), (35, true, 4), (36, true, 4), (37, true, 34), (38, true, 26), (39, true, 26), (40, true, 26), (41, true, 130), (42, true, 26), (43, true, 104), (44, true, 130), (45, true, 26), (46, true, 8), (47, true, 8), (48, true, 8), (49, true, 8), (50, true, 34), (51, true, 52), (52, true, 8), (53, true, 26), (54, true, 26), (55, true, 26), (56, true, 52), (57, true, 26), (58, true, 8), (59, true, 8), (60, true, 34), (61, true, 8), (62, true, 8), (63, true, 34), (64, true, 8), (65, true, 34), (66, true, 2), (67, true, 14), (68, true, 18), (69, true, 8), (70, true, 5), (71, true, 224), (72, true, 250), (73, true, 26), (74, true, 26), (75, true, 500), (77, true, 130), (78, false, 224), (79, false, 104), (80, true, 416)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse73_subset r hr

