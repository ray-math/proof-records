import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse159

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf318 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse159)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 1), (13, true, 1), (15, true, 1), (16, true, 2), (18, true, 2), (20, true, 2), (22, true, 2), (24, true, 4), (26, true, 38), (27, true, 2), (28, true, 2), (29, true, 22), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 20), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 2), (41, true, 40), (42, true, 22), (43, true, 2), (45, true, 2), (46, true, 2), (48, true, 2), (49, true, 4), (51, true, 1), (53, true, 1), (55, true, 1), (56, true, 2), (57, true, 2), (58, true, 2), (60, true, 2), (61, true, 4), (62, true, 2), (63, true, 1), (65, true, 2), (66, true, 2), (67, true, 1), (69, true, 1), (70, true, 2), (72, true, 2), (74, true, 2), (75, true, 4), (76, true, 2), (78, true, 2), (79, true, 4), (81, true, 2), (82, true, 4), (84, true, 4), (85, true, 1), (86, true, 2), (87, true, 40), (88, true, 2), (89, true, 2), (90, true, 2), (91, false, 38), (93, true, 4), (94, true, 24), (96, true, 2), (97, true, 64), (99, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse159_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf319 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse159)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (12, true, 1), (13, true, 1), (14, true, 1), (17, true, 2), (19, true, 2), (21, true, 2), (23, true, 2), (25, true, 4), (26, true, 38), (27, true, 2), (28, true, 2), (30, true, 24), (31, true, 2), (32, true, 2), (34, true, 2), (35, true, 2), (36, true, 24), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 2), (41, true, 40), (43, true, 2), (44, true, 22), (45, true, 2), (47, true, 2), (48, true, 2), (49, true, 4), (50, true, 1), (52, true, 1), (54, true, 1), (56, true, 2), (57, true, 2), (59, true, 2), (60, true, 2), (61, true, 4), (62, true, 2), (64, true, 1), (65, true, 2), (66, true, 1), (68, true, 2), (69, true, 1), (71, true, 2), (73, true, 2), (74, true, 2), (75, true, 4), (77, true, 2), (78, true, 2), (79, true, 4), (80, true, 2), (83, true, 4), (84, true, 4), (85, true, 1), (86, true, 2), (87, true, 40), (88, true, 2), (89, true, 2), (91, false, 38), (93, true, 4), (94, true, 24), (96, true, 2), (97, true, 42), (99, true, 28), (100, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse159_subset r hr


end ProofLab.Erdos1011N41
