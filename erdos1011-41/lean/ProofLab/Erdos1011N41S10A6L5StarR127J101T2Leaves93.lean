import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse93

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf186 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(694, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(694, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse93)
    (cert := [(0, true, 6), (2, true, 6), (3, true, 6), (5, true, 6), (6, true, 2), (7, true, 6), (8, true, 4), (9, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 2), (18, true, 2), (19, true, 6), (21, true, 6), (22, true, 6), (23, true, 2), (25, true, 2), (27, true, 2), (28, true, 2), (29, true, 4), (30, true, 4), (32, true, 14), (33, true, 50), (34, true, 46), (35, true, 6), (36, true, 46), (37, true, 78), (38, true, 8), (39, true, 2), (40, true, 6), (43, true, 6), (44, true, 34), (45, true, 46), (46, true, 40), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 8), (55, true, 6), (56, true, 6), (57, true, 46), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 8), (63, true, 12), (65, true, 2), (67, true, 6), (68, true, 6), (69, true, 12), (71, true, 6), (73, true, 2), (74, true, 2), (75, true, 8), (76, true, 2), (77, true, 2), (78, true, 8), (79, true, 2), (80, true, 8), (81, true, 8), (82, true, 2), (83, true, 1), (84, true, 6), (85, true, 20), (86, true, 4), (87, true, 56), (88, true, 14), (91, false, 14), (92, false, 50), (94, false, 8), (95, true, 74), (96, false, 6), (97, false, 40), (98, true, 40), (99, true, 176)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse93_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf187 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1006, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse93)
    (cert := [(0, true, 14), (1, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (9, true, 14), (10, true, 14), (11, true, 70), (12, true, 14), (13, true, 14), (14, true, 14), (15, true, 14), (16, true, 6), (17, true, 4), (18, true, 2), (20, true, 14), (21, true, 14), (22, true, 14), (24, true, 6), (25, true, 6), (26, true, 2), (27, true, 4), (28, true, 6), (29, true, 10), (30, true, 10), (31, true, 280), (32, true, 42), (33, true, 204), (38, true, 20), (39, true, 6), (41, true, 14), (42, true, 56), (45, true, 14), (47, true, 14), (48, true, 14), (49, true, 14), (50, true, 6), (51, true, 6), (52, true, 6), (53, true, 6), (54, true, 20), (55, true, 14), (56, true, 14), (57, true, 14), (58, true, 6), (59, true, 6), (60, true, 6), (61, true, 6), (62, true, 20), (64, true, 28), (65, true, 6), (66, true, 28), (70, true, 28), (72, true, 14), (73, true, 6), (74, true, 6), (75, true, 20), (76, true, 6), (77, true, 6), (78, true, 20), (79, true, 6), (80, true, 20), (81, true, 20), (82, true, 6), (83, true, 1), (84, true, 14), (85, true, 42), (87, true, 218), (88, true, 34), (89, true, 14), (90, true, 280), (91, false, 42), (92, false, 204), (94, false, 20), (96, false, 14), (97, true, 42), (99, false, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse93_subset r hr


end ProofLab.Erdos1011N41
