import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse246

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf492 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1029, (1 : Int))], some (1 : Int), none⟩, ⟨[(1061, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1029, (1 : Int))], some (1 : Int), none⟩, ⟨[(1061, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse246)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (4, true, 8), (5, true, 14), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 6), (12, true, 6), (13, true, 6), (15, true, 6), (16, true, 2), (17, true, 4), (18, true, 6), (21, true, 6), (22, true, 6), (25, true, 6), (27, true, 6), (30, true, 6), (32, true, 6), (34, true, 6), (35, true, 14), (36, true, 6), (37, true, 134), (38, true, 128), (39, true, 30), (41, true, 6), (42, true, 6), (44, true, 6), (45, true, 8), (46, true, 6), (47, true, 24), (50, true, 6), (51, true, 6), (52, true, 6), (53, true, 12), (54, true, 6), (55, true, 6), (56, true, 6), (57, true, 6), (58, true, 6), (59, true, 6), (60, true, 6), (61, true, 12), (62, true, 2), (63, true, 2), (64, true, 8), (65, true, 6), (66, true, 12), (68, true, 6), (70, true, 12), (73, true, 6), (74, true, 6), (75, true, 12), (76, true, 6), (77, true, 12), (78, true, 12), (79, true, 3), (81, true, 6), (82, true, 6), (83, true, 134), (84, true, 6), (85, true, 6), (87, true, 140), (88, false, 128), (90, true, 30), (91, false, 6), (92, false, 6), (93, false, 6), (94, false, 6), (95, false, 6), (96, false, 12), (97, false, 8), (98, true, 20), (99, false, 24), (100, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse246_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf493 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1029, (1 : Int))], some (1 : Int), none⟩, ⟨[(1061, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1029, (1 : Int))], some (1 : Int), none⟩, ⟨[(1061, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse246)
    (cert := [(0, true, 14), (2, true, 14), (3, true, 14), (4, true, 70), (5, true, 70), (6, true, 14), (7, true, 14), (8, true, 14), (10, true, 14), (11, true, 8), (14, true, 8), (15, true, 14), (16, true, 14), (19, true, 14), (20, true, 8), (23, true, 8), (24, true, 6), (26, true, 2), (27, true, 6), (28, true, 2), (29, true, 14), (31, true, 4), (33, true, 4), (34, true, 14), (35, true, 70), (36, true, 14), (38, true, 246), (39, true, 14), (40, true, 260), (41, true, 8), (42, true, 14), (43, true, 14), (45, true, 56), (46, true, 14), (48, true, 14), (49, true, 70), (50, true, 8), (51, true, 8), (52, true, 8), (53, true, 22), (55, true, 14), (56, true, 14), (57, true, 14), (58, true, 8), (59, true, 8), (60, true, 8), (61, true, 22), (62, true, 28), (65, true, 8), (66, true, 28), (67, true, 14), (69, true, 14), (71, true, 14), (72, true, 14), (74, true, 8), (75, true, 22), (76, true, 8), (77, true, 22), (78, true, 22), (79, true, 4), (80, true, 3), (81, true, 14), (82, true, 14), (83, true, 260), (84, true, 14), (87, true, 14), (88, false, 246), (90, true, 274), (91, false, 8), (92, false, 8), (93, false, 8), (94, false, 8), (95, false, 8), (96, false, 22), (97, false, 56), (98, true, 84), (99, true, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse246_subset r hr


end ProofLab.Erdos1011N41
