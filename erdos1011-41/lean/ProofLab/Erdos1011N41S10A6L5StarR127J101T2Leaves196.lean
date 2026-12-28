import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse196

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf392 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse196)
    (cert := [(1, true, 2), (2, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (17, true, 2), (18, true, 1), (21, true, 1), (22, true, 1), (23, true, 2), (26, true, 2), (27, true, 2), (29, true, 2), (31, true, 4), (33, true, 14), (34, true, 2), (37, true, 38), (38, true, 40), (39, true, 2), (40, true, 1), (41, true, 12), (45, true, 1), (46, true, 1), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 4), (53, true, 1), (54, true, 1), (55, true, 1), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 4), (61, true, 1), (62, true, 2), (64, true, 2), (65, true, 2), (66, true, 1), (68, true, 1), (69, true, 2), (70, true, 2), (72, true, 2), (74, true, 2), (75, true, 14), (76, true, 2), (77, true, 4), (78, true, 2), (79, true, 4), (80, true, 4), (81, true, 4), (83, true, 1), (85, true, 40), (86, true, 2), (87, true, 2), (88, true, 2), (90, false, 38), (91, true, 40), (92, true, 16), (93, false, 2), (94, false, 2), (95, false, 2), (96, false, 2), (97, false, 2), (98, true, 20), (101, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse196_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf393 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], some (1 : Int), none⟩, ⟨[(1064, (1 : Int))], some (1 : Int), none⟩, ⟨[(1032, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse196)
    (cert := [(0, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 4), (15, true, 4), (16, true, 4), (19, true, 2), (20, true, 2), (22, true, 2), (24, true, 4), (25, true, 4), (28, true, 4), (30, true, 4), (32, true, 8), (34, true, 40), (35, true, 4), (36, true, 84), (37, true, 80), (39, true, 4), (40, true, 2), (42, true, 4), (43, true, 4), (44, true, 5), (47, true, 2), (48, true, 36), (49, true, 4), (50, true, 4), (51, true, 4), (52, true, 8), (53, true, 2), (54, true, 2), (56, true, 2), (57, true, 4), (58, true, 4), (59, true, 4), (60, true, 8), (61, true, 4), (63, true, 2), (64, true, 4), (65, true, 3), (67, true, 3), (68, true, 2), (69, true, 4), (70, true, 4), (71, true, 4), (72, true, 4), (73, true, 2), (75, true, 43), (76, true, 4), (77, true, 8), (78, true, 4), (79, true, 8), (80, true, 8), (82, true, 8), (83, true, 2), (84, true, 4), (85, true, 84), (87, true, 4), (88, true, 4), (89, true, 84), (90, false, 80), (92, true, 40), (93, false, 4), (94, false, 4), (95, false, 4), (96, false, 4), (97, false, 4), (98, true, 57), (100, true, 4), (101, true, 8), (102, false, 7), (104, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse196_subset r hr


end ProofLab.Erdos1011N41
