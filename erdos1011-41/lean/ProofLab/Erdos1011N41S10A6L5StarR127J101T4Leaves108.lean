import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse108

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf216 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse108)
    (cert := [(0, true, 80), (1, true, 80), (2, true, 80), (3, true, 80), (7, true, 80), (8, true, 80), (10, true, 80), (14, true, 10), (15, true, 35), (16, true, 35), (17, true, 10), (19, true, 45), (20, true, 48), (21, true, 16), (22, true, 80), (23, true, 80), (24, true, 80), (28, true, 80), (29, true, 80), (30, true, 80), (33, true, 45), (35, true, 80), (36, true, 80), (37, true, 45), (39, true, 45), (40, true, 16), (41, true, 80), (42, true, 80), (44, true, 64), (45, true, 45), (46, true, 45), (48, true, 10), (49, true, 35), (50, true, 32), (51, true, 16), (52, true, 16), (53, true, 50), (54, true, 35), (55, true, 40), (56, true, 35), (57, true, 50), (58, true, 40), (59, true, 10), (60, true, 80), (61, true, 25), (63, true, 20), (64, true, 10), (66, true, 64), (68, true, 64), (70, true, 64), (71, true, 5), (72, true, 24), (73, true, 11), (74, true, 80), (75, true, 80), (77, true, 80), (78, true, 80), (79, false, 64), (81, true, 240), (83, true, 80), (85, true, 160), (86, true, 16), (87, true, 160), (88, true, 160)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse108_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf217 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse108)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (4, true, 2), (5, true, 1), (6, true, 2), (8, true, 2), (9, true, 1), (11, true, 2), (12, true, 2), (13, true, 2), (15, true, 1), (17, true, 1), (18, true, 1), (20, true, 2), (22, true, 2), (23, true, 10), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (30, true, 2), (31, true, 10), (32, true, 1), (34, true, 8), (37, true, 1), (38, true, 1), (43, true, 2), (45, true, 1), (47, true, 1), (48, true, 1), (51, true, 2), (54, true, 2), (55, true, 1), (56, true, 2), (57, true, 1), (61, true, 1), (62, true, 2), (65, true, 2), (67, true, 2), (69, true, 2), (72, true, 1), (74, true, 2), (75, true, 2), (76, true, 2), (78, true, 2), (79, false, 2), (81, true, 14), (82, true, 2), (83, true, 12), (84, true, 4), (86, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse108_subset r hr


end ProofLab.Erdos1011N41
