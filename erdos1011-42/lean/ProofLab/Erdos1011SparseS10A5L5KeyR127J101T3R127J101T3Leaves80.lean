import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse80

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf80 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse80)
    (cert := [(0, true, 33), (1, true, 60), (2, true, 51), (3, true, 60), (4, true, 27), (5, true, 9), (6, true, 60), (7, true, 9), (8, true, 60), (9, true, 27), (10, true, 54), (11, true, 60), (12, true, 60), (13, true, 60), (14, true, 50), (15, true, 6), (16, true, 6), (17, true, 60), (18, true, 30), (19, true, 20), (20, true, 60), (21, true, 50), (22, true, 60), (23, true, 10), (24, true, 40), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 110), (31, true, 110), (32, true, 110), (33, true, 6), (34, true, 6), (35, true, 6), (36, true, 6), (37, true, 30), (38, true, 60), (39, true, 20), (40, true, 10), (41, true, 60), (42, true, 40), (43, true, 50), (44, true, 60), (45, true, 6), (46, true, 6), (47, true, 6), (48, true, 6), (49, true, 220), (50, true, 6), (51, true, 220), (52, true, 110), (53, true, 220), (54, true, 110), (55, true, 6), (56, true, 6), (57, true, 6), (58, true, 6), (59, true, 6), (60, true, 6), (61, true, 49), (62, true, 24), (63, true, 60), (64, true, 60), (65, true, 60), (66, true, 60), (67, true, 60), (70, true, 60), (73, false, 1324)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse80_subset r hr

