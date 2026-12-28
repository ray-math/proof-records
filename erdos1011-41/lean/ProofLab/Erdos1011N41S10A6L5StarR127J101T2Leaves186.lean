import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse186

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf372 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse186)
    (cert := [(2, true, 10), (3, true, 59), (4, true, 12), (6, true, 59), (7, true, 12), (8, true, 12), (9, true, 12), (10, true, 12), (11, true, 12), (12, true, 12), (13, true, 2), (15, true, 2), (17, true, 12), (19, true, 12), (21, true, 12), (24, true, 2), (25, true, 2), (27, true, 2), (30, true, 2), (32, true, 10), (33, true, 4), (34, true, 12), (35, true, 12), (38, true, 149), (39, true, 137), (42, true, 59), (43, true, 2), (44, true, 12), (45, true, 12), (46, true, 12), (47, true, 59), (48, true, 12), (49, true, 47), (50, true, 12), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 14), (56, true, 12), (58, true, 12), (60, true, 12), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 14), (65, true, 24), (67, true, 2), (68, true, 24), (70, true, 1), (71, true, 11), (73, true, 12), (75, true, 12), (76, true, 2), (77, true, 14), (78, true, 2), (79, true, 14), (80, true, 14), (81, true, 1), (82, true, 5), (83, true, 12), (84, true, 149), (85, true, 12), (87, true, 12), (88, true, 12), (89, true, 149), (90, false, 137), (92, true, 12), (93, false, 2), (94, false, 2), (95, false, 2), (96, false, 2), (97, false, 2), (98, false, 12), (99, false, 14), (100, false, 47), (101, true, 12), (103, true, 59), (104, true, 83)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse186_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf373 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse186)
    (cert := [(0, true, 6), (1, true, 6), (3, true, 20), (5, true, 6), (6, true, 20), (8, true, 6), (9, true, 6), (10, true, 6), (14, true, 6), (16, true, 6), (18, true, 6), (19, true, 6), (20, true, 4), (22, true, 2), (23, true, 6), (26, true, 6), (28, true, 6), (29, true, 6), (31, true, 6), (33, true, 6), (34, true, 6), (35, true, 6), (36, true, 20), (37, true, 6), (39, true, 134), (40, true, 6), (41, true, 140), (43, true, 6), (44, true, 6), (48, true, 6), (49, true, 14), (51, true, 6), (52, true, 6), (53, true, 6), (54, true, 6), (55, true, 12), (57, true, 6), (58, true, 6), (59, true, 6), (61, true, 6), (62, true, 6), (63, true, 6), (64, true, 12), (65, true, 8), (66, true, 4), (67, true, 6), (68, true, 8), (69, true, 4), (70, true, 6), (72, true, 2), (74, true, 10), (76, true, 6), (77, true, 12), (78, true, 6), (79, true, 12), (80, true, 12), (81, true, 3), (83, true, 6), (84, true, 134), (85, true, 6), (86, true, 6), (87, true, 6), (90, false, 134), (91, true, 146), (92, true, 6), (93, false, 6), (94, false, 6), (95, false, 6), (96, false, 6), (97, false, 6), (98, false, 6), (99, false, 12), (100, false, 14), (101, true, 26), (102, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse186_subset r hr


end ProofLab.Erdos1011N41
