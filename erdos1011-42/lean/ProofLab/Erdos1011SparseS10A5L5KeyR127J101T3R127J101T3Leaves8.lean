import ProofLab.Erdos1011SparseS10A5L5KeyR127J101T3R127J101T3Sparse8

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l5_R127J101t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 73 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l5_R127J101t3_sparse8)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 5), (6, true, 5), (7, true, 10), (8, true, 10), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 6), (15, true, 6), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 12), (21, true, 5), (22, true, 2), (23, true, 5), (24, true, 5), (25, true, 2), (26, true, 2), (27, true, 12), (28, true, 2), (29, true, 2), (30, true, 12), (31, true, 2), (32, true, 12), (33, true, 12), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 12), (39, true, 5), (40, true, 2), (41, true, 5), (42, true, 5), (43, true, 2), (44, true, 2), (45, true, 12), (46, true, 2), (47, true, 2), (48, true, 4), (49, true, 8), (50, true, 2), (51, true, 12), (52, true, 12), (53, true, 5), (54, true, 2), (55, true, 5), (56, true, 5), (57, true, 2), (58, true, 2), (59, true, 12), (60, true, 2), (61, true, 2), (62, true, 12), (63, true, 2), (64, true, 12), (65, true, 12), (66, true, 2), (67, true, 5), (68, true, 10), (69, true, 1), (70, true, 1), (71, true, 8), (72, true, 2), (73, true, 2), (74, true, 10), (75, true, 5), (76, true, 10), (77, true, 5), (78, true, 2), (79, true, 12), (80, true, 12), (81, true, 2), (82, true, 12), (83, true, 12), (84, true, 12), (85, true, 2), (86, true, 3), (87, true, 10), (88, true, 10), (89, true, 8), (90, true, 10), (91, true, 10), (92, true, 10), (93, false, 102), (95, true, 10), (96, false, 46), (98, false, 102), (99, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a5l5_R127J101t3_sparse8_subset r hr

