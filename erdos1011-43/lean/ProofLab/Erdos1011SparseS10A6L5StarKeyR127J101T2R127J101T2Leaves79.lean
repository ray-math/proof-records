import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T2R127J101T2Sparse79

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t2_leaf79 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t2_sparse79)
    (cert := [(0, true, 24), (1, true, 24), (2, true, 8), (3, true, 24), (4, true, 8), (5, true, 16), (6, true, 24), (7, true, 24), (8, true, 24), (9, true, 6), (10, true, 6), (11, true, 16), (12, true, 8), (13, true, 8), (14, true, 16), (15, true, 6), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 18), (20, true, 12), (21, true, 16), (22, true, 194), (23, true, 6), (24, true, 16), (25, true, 16), (26, true, 16), (27, true, 6), (28, true, 6), (29, true, 24), (30, true, 24), (31, true, 24), (32, true, 40), (33, true, 24), (34, true, 218), (35, true, 24), (36, true, 6), (37, true, 30), (38, true, 16), (39, true, 16), (40, true, 16), (41, true, 6), (42, true, 6), (43, true, 6), (44, true, 6), (45, true, 30), (46, true, 8), (47, true, 24), (48, true, 8), (49, true, 6), (50, true, 8), (51, true, 8), (52, true, 24), (53, true, 8), (54, true, 8), (55, true, 8), (56, true, 24), (57, true, 8), (58, true, 6), (59, true, 6), (60, true, 30), (61, true, 6), (62, true, 6), (63, true, 30), (64, true, 6), (65, true, 24), (66, true, 6), (67, true, 30), (68, true, 3), (69, true, 1), (70, true, 8), (71, true, 16), (72, true, 24), (73, true, 218), (74, true, 24), (75, true, 24), (78, false, 194), (81, true, 372), (82, false, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t2_sparse79_subset r hr

