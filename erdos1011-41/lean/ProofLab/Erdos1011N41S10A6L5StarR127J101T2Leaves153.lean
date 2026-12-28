import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse153

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf306 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse153)
    (cert := [(0, true, 14), (1, true, 14), (3, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (9, true, 56), (11, true, 6), (12, true, 6), (13, true, 14), (14, true, 14), (15, true, 14), (17, true, 6), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 2), (22, true, 8), (23, true, 2), (24, true, 8), (25, true, 42), (27, true, 42), (28, true, 126), (29, true, 50), (30, true, 14), (31, true, 6), (32, true, 14), (34, true, 14), (36, true, 14), (37, true, 6), (38, true, 6), (39, true, 6), (40, true, 6), (41, true, 20), (42, true, 14), (44, true, 14), (45, true, 14), (47, true, 6), (48, true, 6), (49, true, 6), (50, true, 6), (51, true, 20), (53, true, 14), (54, true, 14), (55, true, 6), (57, true, 28), (59, true, 14), (60, true, 28), (64, true, 14), (65, true, 6), (66, true, 6), (68, true, 20), (69, true, 6), (70, true, 6), (71, true, 20), (72, true, 14), (73, true, 14), (74, true, 98), (75, true, 14), (76, true, 14), (77, true, 190), (78, true, 14), (80, true, 20), (81, true, 20), (82, true, 6), (83, true, 1), (84, true, 140), (85, true, 14), (86, true, 64), (87, true, 14), (90, false, 126), (91, false, 50), (92, true, 14), (94, true, 352), (95, false, 42), (96, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse153_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf307 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse153)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (13, true, 2), (14, true, 2), (16, true, 2), (24, true, 2), (26, true, 12), (28, true, 4), (29, true, 2), (32, true, 2), (33, true, 10), (35, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (46, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (56, true, 4), (58, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (67, true, 2), (71, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 2), (77, true, 8), (79, true, 8), (80, true, 2), (81, true, 2), (83, true, 1), (84, true, 4), (85, true, 2), (86, true, 4), (87, true, 2), (88, true, 2), (90, false, 4), (91, false, 2), (94, true, 26), (96, true, 12), (97, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse153_subset r hr


end ProofLab.Erdos1011N41
