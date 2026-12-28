import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse270

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf540 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse270)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 2), (17, true, 2), (19, true, 2), (20, true, 2), (22, true, 4), (25, true, 2), (26, true, 22), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 42), (31, true, 2), (32, true, 2), (33, true, 22), (34, true, 1), (35, true, 20), (38, true, 1), (39, true, 1), (40, true, 2), (41, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 4), (47, true, 1), (48, true, 1), (49, true, 1), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 4), (56, true, 1), (57, true, 2), (59, true, 2), (60, true, 1), (61, true, 2), (62, true, 1), (63, true, 1), (64, true, 1), (65, true, 2), (66, true, 2), (69, true, 4), (71, true, 2), (72, true, 2), (73, true, 4), (74, true, 2), (75, true, 4), (76, true, 4), (77, true, 1), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (84, true, 2), (85, true, 26), (86, false, 42), (87, true, 2), (88, true, 2), (89, true, 24), (90, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse270_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf541 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse270)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 10), (8, true, 12), (10, true, 2), (11, true, 2), (12, true, 6), (13, true, 6), (14, true, 6), (16, true, 2), (18, true, 2), (19, true, 2), (21, true, 2), (23, true, 8), (24, true, 6), (25, true, 12), (26, true, 12), (27, true, 12), (28, true, 12), (29, true, 12), (30, true, 100), (31, true, 2), (32, true, 12), (34, true, 6), (36, true, 12), (37, true, 12), (38, true, 6), (39, true, 6), (40, true, 12), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 14), (47, true, 6), (48, true, 6), (49, true, 6), (50, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 14), (56, true, 6), (57, true, 12), (58, true, 2), (60, true, 6), (61, true, 12), (62, true, 6), (63, true, 6), (64, true, 6), (65, true, 2), (67, true, 2), (68, true, 6), (70, true, 8), (71, true, 2), (72, true, 2), (73, true, 14), (74, true, 2), (75, true, 14), (76, true, 14), (77, true, 1), (78, true, 5), (79, true, 12), (80, true, 12), (81, true, 12), (82, true, 12), (84, true, 12), (85, true, 36), (86, false, 100), (87, true, 12), (88, true, 12), (89, true, 12), (90, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse270_subset r hr


end ProofLab.Erdos1011N41
