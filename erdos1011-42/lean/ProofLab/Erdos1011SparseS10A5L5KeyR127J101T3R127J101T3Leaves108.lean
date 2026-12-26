import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse108

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf108 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(38, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(38, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse108)
    (cert := [(0, true, 126), (1, true, 126), (2, true, 126), (3, true, 126), (4, true, 126), (5, true, 126), (6, true, 126), (7, true, 126), (8, true, 48), (9, true, 48), (10, true, 126), (11, true, 126), (12, true, 84), (13, true, 14), (14, true, 28), (15, true, 48), (16, true, 48), (17, true, 42), (18, true, 6), (19, true, 48), (20, true, 48), (21, true, 14), (22, true, 14), (23, true, 98), (24, true, 126), (25, true, 126), (26, true, 30), (27, true, 18), (28, true, 48), (29, true, 18), (30, true, 30), (31, true, 42), (32, true, 6), (33, true, 126), (34, true, 126), (35, true, 126), (36, true, 48), (37, true, 48), (38, true, 48), (39, true, 48), (40, true, 140), (41, true, 112), (42, true, 48), (43, true, 252), (44, true, 126), (45, true, 56), (46, true, 14), (47, true, 42), (48, true, 140), (49, true, 14), (50, true, 140), (51, true, 36), (52, true, 12), (53, true, 30), (54, true, 18), (55, true, 48), (56, true, 24), (57, true, 24), (58, true, 48), (59, true, 48), (60, true, 15), (61, true, 126), (62, true, 126), (63, true, 126), (64, true, 126), (65, true, 126), (75, true, 126), (76, true, 126), (77, true, 126), (78, false, 630)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse108_subset r hr

