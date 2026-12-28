import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse217

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf434 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse217)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (9, true, 1), (11, true, 1), (12, true, 1), (14, true, 2), (15, true, 2), (17, true, 2), (19, true, 2), (21, true, 4), (23, true, 20), (24, true, 1), (25, true, 38), (26, true, 2), (27, true, 1), (28, true, 2), (29, true, 1), (30, true, 2), (31, true, 20), (32, true, 1), (34, true, 1), (35, true, 18), (37, true, 2), (38, true, 2), (39, true, 2), (41, true, 4), (42, true, 1), (43, true, 1), (44, true, 1), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 40), (53, true, 2), (54, true, 4), (55, true, 1), (56, true, 2), (57, true, 2), (58, true, 1), (59, true, 2), (60, true, 1), (61, true, 1), (62, true, 1), (63, true, 2), (64, true, 2), (66, true, 4), (67, true, 2), (68, true, 2), (69, true, 4), (70, true, 2), (72, true, 4), (73, true, 4), (75, true, 1), (76, true, 40), (77, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (82, false, 38), (84, true, 20), (85, false, 2), (86, true, 48), (87, true, 1), (88, true, 3), (92, true, 22), (93, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse217_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf435 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(840, (1 : Int))], some (1 : Int), none⟩, ⟨[(968, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse217)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 1), (10, true, 1), (12, true, 1), (13, true, 2), (16, true, 2), (18, true, 2), (20, true, 2), (22, true, 4), (23, true, 20), (25, true, 38), (26, true, 2), (28, true, 2), (29, true, 1), (30, true, 20), (31, true, 20), (33, true, 1), (34, true, 1), (36, true, 20), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 18), (41, true, 4), (42, true, 1), (43, true, 1), (44, true, 1), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 20), (50, true, 2), (51, true, 2), (52, true, 58), (53, true, 2), (54, true, 4), (55, true, 1), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 1), (60, true, 1), (61, true, 2), (63, true, 2), (65, true, 2), (66, true, 4), (67, true, 2), (68, true, 2), (69, true, 4), (71, true, 2), (72, true, 4), (74, true, 4), (75, true, 1), (76, true, 40), (77, true, 20), (78, true, 20), (79, true, 20), (80, true, 2), (82, false, 38), (84, true, 20), (85, false, 20), (86, true, 84), (88, true, 2), (92, true, 40), (93, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse217_subset r hr


end ProofLab.Erdos1011N41
