import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse185

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf370 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse185)
    (cert := [(0, true, 10), (1, true, 59), (2, true, 12), (3, true, 59), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 12), (10, true, 2), (12, true, 2), (13, true, 12), (15, true, 12), (17, true, 12), (19, true, 2), (21, true, 2), (23, true, 2), (25, true, 2), (26, true, 10), (28, true, 4), (30, true, 12), (31, true, 12), (32, true, 59), (33, true, 149), (34, true, 137), (36, true, 2), (37, true, 12), (40, true, 12), (41, true, 12), (42, true, 59), (43, true, 12), (44, true, 47), (45, true, 12), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 14), (51, true, 12), (53, true, 12), (54, true, 12), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 14), (59, true, 24), (61, true, 2), (62, true, 24), (64, true, 1), (65, true, 11), (68, true, 12), (70, true, 12), (71, true, 2), (72, true, 14), (73, true, 2), (74, true, 14), (75, true, 14), (76, true, 1), (77, true, 5), (78, true, 12), (79, true, 149), (80, true, 12), (81, true, 12), (82, true, 12), (83, true, 149), (84, false, 137), (86, true, 12), (87, false, 2), (88, false, 2), (89, false, 2), (90, false, 2), (91, false, 2), (92, false, 12), (93, false, 14), (94, false, 47), (95, true, 71), (98, true, 83)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse185_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf371 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(1096, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse185)
    (cert := [(1, true, 10), (2, true, 6), (3, true, 10), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (11, true, 6), (12, true, 6), (14, true, 6), (16, true, 6), (17, true, 6), (18, true, 6), (20, true, 6), (22, true, 6), (24, true, 6), (27, true, 12), (29, true, 30), (30, true, 6), (31, true, 6), (33, true, 130), (34, true, 124), (35, true, 10), (36, true, 6), (38, true, 6), (39, true, 24), (43, true, 6), (44, true, 4), (46, true, 6), (47, true, 6), (48, true, 6), (49, true, 6), (50, true, 12), (52, true, 6), (53, true, 6), (54, true, 6), (55, true, 6), (56, true, 6), (57, true, 6), (58, true, 12), (59, true, 10), (60, true, 2), (61, true, 6), (62, true, 4), (63, true, 8), (66, true, 6), (67, true, 6), (69, true, 6), (71, true, 6), (72, true, 12), (73, true, 6), (74, true, 12), (75, true, 12), (76, true, 3), (78, true, 6), (79, true, 130), (80, true, 6), (81, true, 6), (82, true, 6), (83, true, 130), (84, false, 124), (86, true, 36), (87, false, 6), (88, false, 6), (89, false, 6), (90, false, 6), (91, false, 6), (92, false, 6), (93, false, 12), (94, false, 4), (95, true, 6), (97, true, 10), (98, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse185_subset r hr


end ProofLab.Erdos1011N41
