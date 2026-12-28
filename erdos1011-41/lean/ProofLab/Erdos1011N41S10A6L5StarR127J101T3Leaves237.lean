import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse237

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf474 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse237)
    (cert := [(1, true, 6), (2, true, 6), (4, true, 14), (5, true, 6), (7, true, 6), (8, true, 24), (9, true, 6), (10, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (17, true, 6), (18, true, 18), (19, true, 6), (20, true, 42), (21, true, 18), (22, true, 18), (26, true, 6), (27, true, 14), (28, true, 6), (29, true, 6), (30, true, 32), (32, true, 6), (33, true, 6), (36, true, 6), (37, true, 6), (38, true, 6), (39, true, 6), (41, true, 12), (42, true, 2), (43, true, 4), (45, true, 6), (46, true, 8), (48, true, 6), (49, true, 6), (51, true, 12), (52, true, 2), (53, true, 10), (54, true, 6), (55, true, 12), (57, true, 6), (60, true, 6), (61, true, 6), (62, true, 6), (63, true, 6), (64, true, 3), (65, true, 6), (66, true, 6), (68, true, 6), (69, true, 6), (71, false, 18), (72, true, 6), (73, true, 66), (76, true, 6), (77, true, 18), (78, false, 12), (79, true, 14), (80, true, 32), (81, false, 8), (82, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse237_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf475 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(878, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse237)
    (cert := [(0, true, 6), (1, true, 6), (3, true, 6), (4, true, 20), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (11, true, 6), (13, true, 6), (15, true, 6), (16, true, 6), (18, true, 18), (19, true, 6), (23, true, 12), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 20), (29, true, 6), (30, true, 20), (31, true, 6), (33, true, 6), (34, true, 6), (35, true, 6), (36, true, 6), (37, true, 12), (40, true, 6), (41, true, 12), (43, true, 6), (44, true, 6), (46, true, 14), (47, true, 6), (50, true, 6), (51, true, 12), (52, true, 8), (53, true, 4), (54, true, 6), (56, true, 12), (58, true, 2), (59, true, 4), (60, true, 6), (61, true, 6), (62, true, 6), (63, true, 6), (64, true, 3), (65, true, 6), (66, true, 6), (67, true, 6), (68, true, 6), (72, true, 18), (73, true, 24), (75, true, 6), (77, true, 18), (78, false, 12), (79, true, 20), (80, true, 20), (81, false, 14), (82, true, 12), (83, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse237_subset r hr


end ProofLab.Erdos1011N41
