import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse244

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf488 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1029, (1 : Int))], some (1 : Int), none⟩, ⟨[(1061, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1029, (1 : Int))], some (1 : Int), none⟩, ⟨[(1061, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse244)
    (cert := [(1, true, 6), (3, true, 6), (5, true, 14), (6, true, 6), (8, true, 14), (9, true, 6), (11, true, 14), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 6), (18, true, 6), (19, true, 6), (20, true, 6), (22, true, 6), (24, true, 6), (26, true, 6), (27, true, 6), (30, true, 6), (31, true, 6), (32, true, 6), (33, true, 6), (34, true, 18), (35, true, 148), (36, true, 142), (37, true, 18), (38, true, 6), (39, true, 12), (40, true, 6), (42, true, 6), (43, true, 8), (45, true, 6), (46, true, 12), (50, true, 6), (51, true, 6), (52, true, 6), (53, true, 12), (54, true, 6), (55, true, 6), (56, true, 6), (57, true, 6), (59, true, 6), (60, true, 6), (61, true, 6), (62, true, 12), (63, true, 2), (64, true, 10), (65, true, 6), (66, true, 8), (67, true, 4), (69, true, 6), (70, true, 6), (72, true, 6), (74, true, 6), (75, true, 6), (76, true, 12), (77, true, 6), (78, true, 12), (79, true, 12), (80, true, 3), (81, true, 6), (83, true, 148), (84, true, 6), (85, true, 6), (87, true, 166), (88, false, 142), (90, true, 18), (91, false, 6), (92, false, 6), (93, false, 6), (94, false, 6), (95, false, 6), (96, false, 12), (97, false, 8), (99, true, 6), (100, false, 12), (101, false, 12), (102, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse244_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf489 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1029, (1 : Int))], some (1 : Int), none⟩, ⟨[(1061, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(837, (1 : Int))], some (1 : Int), none⟩, ⟨[(965, (1 : Int))], some (1 : Int), none⟩, ⟨[(1029, (1 : Int))], some (1 : Int), none⟩, ⟨[(1061, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse244)
    (cert := [(0, true, 2), (2, true, 6), (4, true, 2), (5, true, 14), (6, true, 2), (7, true, 2), (8, true, 14), (9, true, 2), (10, true, 2), (11, true, 14), (12, true, 2), (13, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (23, true, 2), (25, true, 2), (28, true, 2), (29, true, 2), (31, true, 4), (34, true, 18), (35, true, 68), (36, true, 66), (38, true, 2), (39, true, 16), (40, true, 2), (41, true, 2), (43, true, 12), (44, true, 2), (47, true, 2), (48, true, 2), (49, true, 30), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 4), (55, true, 2), (56, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 4), (63, true, 4), (65, true, 2), (66, true, 4), (68, true, 2), (71, true, 2), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 4), (77, true, 2), (78, true, 4), (79, true, 4), (80, true, 1), (81, true, 2), (82, true, 2), (83, true, 66), (84, true, 2), (85, true, 2), (87, true, 86), (88, false, 66), (91, false, 2), (92, false, 2), (93, false, 2), (94, false, 2), (95, false, 2), (96, false, 4), (97, false, 12), (100, false, 16), (101, true, 34)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse244_subset r hr


end ProofLab.Erdos1011N41
