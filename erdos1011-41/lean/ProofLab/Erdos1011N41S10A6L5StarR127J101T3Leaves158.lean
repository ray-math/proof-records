import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse158

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf316 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse158)
    (cert := [(0, true, 6), (1, true, 4), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 4), (6, true, 47), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 2), (11, true, 6), (12, true, 6), (15, true, 8), (17, true, 4), (18, true, 4), (19, true, 6), (20, true, 2), (25, true, 2), (26, true, 6), (28, true, 81), (29, true, 6), (30, true, 6), (31, true, 87), (32, true, 6), (33, true, 6), (34, true, 6), (36, true, 41), (40, true, 2), (41, true, 6), (43, true, 8), (49, true, 8), (50, true, 6), (51, true, 2), (52, true, 6), (53, true, 2), (54, true, 6), (55, true, 2), (60, true, 8), (61, true, 16), (66, true, 16), (67, true, 8), (70, true, 16), (72, true, 7), (73, true, 1), (76, true, 8), (79, true, 8), (81, true, 2), (82, true, 6), (84, true, 8), (85, true, 4), (87, true, 6), (88, true, 6), (89, true, 87), (90, true, 6), (91, false, 81), (93, true, 99), (94, true, 12), (96, true, 6), (98, false, 49)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse158_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf317 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse158)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (16, true, 1), (18, true, 1), (19, true, 1), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 2), (27, true, 4), (28, true, 38), (29, true, 2), (30, true, 2), (31, true, 62), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (37, true, 2), (38, true, 2), (39, true, 21), (40, true, 1), (42, true, 1), (44, true, 22), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 4), (50, true, 1), (53, true, 1), (54, true, 1), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 4), (62, true, 3), (63, true, 2), (64, true, 1), (65, true, 2), (68, true, 1), (69, true, 1), (71, true, 1), (74, true, 2), (75, true, 2), (76, true, 4), (77, true, 2), (78, true, 2), (79, true, 4), (80, true, 2), (83, true, 4), (84, true, 4), (86, true, 1), (87, true, 2), (88, true, 2), (89, true, 40), (90, true, 2), (91, false, 38), (93, true, 66), (94, true, 4), (96, true, 2), (97, false, 22), (98, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse158_subset r hr


end ProofLab.Erdos1011N41
