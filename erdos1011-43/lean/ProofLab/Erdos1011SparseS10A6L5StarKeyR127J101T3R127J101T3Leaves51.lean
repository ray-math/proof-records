import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T3R127J101T3Sparse51

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t3_leaf51 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t3_sparse51)
    (cert := [(0, true, 26), (1, true, 26), (2, true, 26), (3, true, 26), (4, true, 26), (5, true, 26), (6, true, 26), (7, true, 26), (8, true, 26), (9, true, 26), (10, true, 26), (11, true, 16), (12, true, 2), (13, true, 18), (14, true, 26), (15, true, 26), (16, true, 26), (17, true, 18), (18, true, 18), (19, true, 18), (20, true, 8), (21, true, 10), (22, true, 8), (23, true, 36), (24, true, 426), (25, true, 26), (26, true, 634), (27, true, 26), (28, true, 26), (29, true, 18), (30, true, 26), (31, true, 26), (32, true, 26), (33, true, 182), (34, true, 18), (35, true, 18), (36, true, 18), (37, true, 18), (38, true, 44), (39, true, 26), (40, true, 26), (41, true, 26), (42, true, 18), (43, true, 18), (44, true, 18), (45, true, 18), (46, true, 44), (47, true, 26), (48, true, 26), (49, true, 18), (50, true, 52), (51, true, 26), (52, true, 52), (53, true, 26), (54, true, 18), (55, true, 18), (56, true, 44), (57, true, 10), (58, true, 8), (59, true, 18), (60, true, 44), (61, true, 18), (62, true, 44), (63, true, 44), (64, true, 9), (65, true, 4), (66, true, 452), (67, true, 26), (68, true, 26), (69, true, 26), (70, false, 426), (73, true, 660), (74, true, 52), (76, false, 182)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t3_sparse51_subset r hr

