import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse52

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf104 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse52)
    (cert := [(0, true, 8), (1, true, 8), (3, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (10, true, 8), (12, true, 8), (13, true, 8), (14, true, 8), (15, true, 1), (16, true, 1), (17, true, 5), (18, true, 6), (19, true, 1), (21, true, 3), (22, true, 1), (23, true, 3), (24, true, 8), (25, true, 8), (26, true, 8), (27, true, 8), (30, true, 16), (31, true, 8), (32, true, 8), (33, true, 8), (34, true, 160), (35, true, 8), (36, true, 8), (37, true, 7), (39, true, 7), (40, true, 5), (41, true, 2), (42, true, 8), (43, true, 56), (47, true, 8), (48, true, 8), (49, true, 8), (50, true, 16), (51, true, 7), (52, true, 7), (53, true, 7), (54, true, 8), (55, true, 8), (56, true, 224), (57, true, 8), (58, true, 8), (59, true, 8), (60, true, 8), (61, true, 16), (63, true, 15), (64, true, 8), (65, true, 2), (67, true, 13), (69, true, 6), (71, true, 15), (73, true, 6), (74, true, 8), (75, true, 8), (76, true, 16), (78, true, 8), (79, true, 8), (80, true, 16), (81, true, 8), (82, true, 16), (83, true, 3), (85, true, 1), (86, true, 8), (87, true, 8), (88, true, 168), (89, true, 8), (90, false, 16), (93, false, 160), (96, true, 240), (98, true, 24), (99, true, 8), (100, false, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse52_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf105 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse52)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 1), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (17, true, 2), (20, true, 2), (23, true, 2), (28, true, 1), (29, true, 1), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 8), (35, true, 2), (37, true, 2), (38, true, 2), (40, true, 2), (44, true, 27), (45, true, 35), (46, true, 27), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (55, true, 27), (57, true, 27), (61, true, 2), (62, true, 4), (66, true, 4), (68, true, 2), (70, true, 4), (72, true, 2), (76, true, 2), (77, true, 25), (80, true, 2), (82, true, 2), (84, true, 1), (86, true, 2), (87, true, 2), (88, true, 10), (89, true, 2), (90, false, 2), (93, false, 8), (96, true, 54), (97, false, 25), (98, true, 6), (99, true, 2), (100, true, 89)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse52_subset r hr


end ProofLab.Erdos1011N41
