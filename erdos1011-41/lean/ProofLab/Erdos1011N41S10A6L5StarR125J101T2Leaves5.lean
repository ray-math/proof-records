import ProofLab.Erdos1011N41S10A6L5StarR125J101T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(777, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(777, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t2_sparse5)
    (cert := [(0, true, 20), (1, true, 20), (3, true, 20), (4, true, 20), (5, true, 20), (7, true, 6), (8, true, 20), (9, true, 14), (10, true, 20), (11, true, 20), (13, true, 20), (14, true, 20), (16, true, 14), (17, true, 8), (19, true, 6), (20, true, 20), (22, true, 140), (23, true, 20), (24, true, 20), (25, true, 20), (26, true, 140), (27, true, 120), (30, true, 14), (31, true, 12), (33, true, 2), (35, true, 20), (37, true, 14), (40, true, 10), (41, true, 4), (43, true, 20), (45, true, 6), (46, true, 6), (47, true, 2), (48, true, 20), (49, true, 14), (50, true, 14), (52, true, 6), (53, true, 10), (54, true, 18), (56, true, 20), (59, true, 20), (62, true, 20), (65, true, 20), (66, true, 20), (68, true, 7), (69, true, 3), (70, true, 20), (71, true, 20), (73, true, 20), (74, true, 20), (75, true, 20), (77, true, 140), (79, true, 40), (82, true, 20), (83, true, 140), (84, false, 120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R125J101t2_sparse5_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R125J101t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(777, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 125 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(905, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(777, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R125J101t2_sparse5)
    (cert := [(0, true, 8), (2, true, 10), (4, true, 10), (6, true, 2), (8, true, 10), (10, true, 10), (11, true, 10), (12, true, 8), (13, true, 18), (14, true, 10), (15, true, 10), (16, true, 8), (17, true, 6), (18, true, 10), (19, true, 2), (21, true, 18), (22, true, 18), (23, true, 18), (24, true, 106), (25, true, 18), (26, true, 18), (28, true, 18), (29, true, 10), (30, true, 8), (31, true, 4), (32, true, 4), (33, true, 10), (34, true, 8), (36, true, 18), (37, true, 10), (38, true, 2), (39, true, 6), (41, true, 18), (42, true, 96), (44, true, 18), (47, true, 18), (48, true, 10), (49, true, 26), (51, true, 18), (52, true, 6), (53, true, 10), (55, true, 20), (57, true, 10), (58, true, 8), (60, true, 2), (61, true, 16), (63, true, 18), (64, true, 10), (65, true, 8), (67, true, 18), (68, true, 9), (70, true, 18), (71, true, 10), (72, true, 18), (73, true, 8), (74, true, 10), (75, true, 10), (77, true, 18), (79, true, 124), (80, false, 8), (81, false, 96), (82, true, 18), (83, true, 18), (84, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R125J101t2_sparse5_subset r hr


end ProofLab.Erdos1011N41
