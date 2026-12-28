import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse156

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf312 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse156)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 2), (13, true, 2), (15, true, 2), (17, true, 2), (21, true, 2), (22, true, 2), (23, true, 28), (24, true, 2), (25, true, 2), (26, true, 20), (27, true, 2), (28, true, 1), (29, true, 1), (30, true, 1), (31, true, 2), (32, true, 30), (33, true, 2), (34, true, 2), (35, true, 30), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 4), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 2), (45, true, 10), (46, true, 2), (47, true, 8), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 4), (53, true, 2), (54, true, 1), (55, true, 2), (56, true, 1), (57, true, 2), (58, true, 1), (59, true, 1), (60, true, 1), (61, true, 2), (62, true, 2), (63, true, 4), (64, true, 2), (65, true, 2), (66, true, 4), (67, true, 2), (68, true, 4), (69, true, 4), (70, true, 1), (72, true, 2), (73, true, 20), (74, true, 30), (75, true, 2), (76, true, 2), (77, true, 2), (78, false, 28), (80, true, 4), (81, false, 20), (83, true, 32), (84, true, 12), (85, true, 34), (86, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse156_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf313 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse156)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 6), (7, true, 6), (9, true, 7), (10, true, 7), (11, true, 7), (12, true, 6), (13, true, 6), (14, true, 6), (16, true, 6), (18, true, 2), (19, true, 8), (20, true, 8), (21, true, 2), (23, true, 100), (24, true, 14), (25, true, 14), (26, true, 76), (27, true, 6), (28, true, 7), (29, true, 7), (30, true, 7), (31, true, 14), (32, true, 114), (33, true, 6), (34, true, 14), (35, true, 90), (36, true, 14), (37, true, 6), (38, true, 6), (39, true, 6), (40, true, 20), (41, true, 7), (42, true, 7), (43, true, 7), (44, true, 14), (45, true, 14), (46, true, 6), (48, true, 8), (49, true, 6), (50, true, 6), (51, true, 6), (52, true, 20), (53, true, 14), (54, true, 7), (55, true, 6), (56, true, 7), (57, true, 14), (58, true, 7), (59, true, 7), (60, true, 7), (61, true, 6), (62, true, 6), (63, true, 20), (64, true, 6), (65, true, 6), (66, true, 20), (67, true, 6), (68, true, 20), (69, true, 20), (70, true, 3), (71, true, 4), (72, true, 14), (73, true, 76), (74, true, 114), (75, true, 14), (76, true, 14), (77, true, 14), (78, false, 100), (80, true, 28), (81, false, 76), (83, true, 128), (84, true, 28), (85, true, 118), (86, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse156_subset r hr


end ProofLab.Erdos1011N41
