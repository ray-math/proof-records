import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse243

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf486 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse243)
    (cert := [(0, true, 96), (1, true, 16), (2, true, 16), (3, true, 16), (4, true, 16), (5, true, 16), (6, true, 16), (7, true, 16), (8, true, 16), (9, true, 16), (10, true, 16), (12, true, 16), (14, true, 11), (16, true, 1), (17, true, 10), (18, true, 11), (19, true, 16), (22, true, 16), (23, true, 16), (24, true, 16), (27, true, 16), (28, true, 16), (29, true, 144), (30, true, 96), (31, true, 80), (32, true, 16), (33, true, 16), (34, true, 368), (35, true, 16), (36, true, 5), (37, true, 6), (38, true, 48), (41, true, 11), (43, true, 11), (44, true, 16), (45, true, 16), (46, true, 16), (47, true, 16), (48, true, 32), (50, true, 11), (52, true, 6), (53, true, 5), (54, true, 6), (55, true, 5), (56, true, 16), (57, true, 16), (58, true, 16), (59, true, 16), (60, true, 32), (61, true, 8), (62, true, 19), (64, true, 16), (67, true, 27), (69, true, 2), (70, true, 4), (72, true, 5), (73, true, 10), (75, true, 12), (78, true, 6), (80, true, 16), (81, true, 16), (82, true, 32), (83, true, 16), (84, true, 16), (85, true, 32), (86, true, 16), (87, true, 32), (88, true, 32), (89, true, 3), (90, true, 5), (91, true, 96), (92, true, 16), (93, true, 96), (94, true, 16), (95, true, 16), (96, true, 240), (97, true, 32), (98, false, 80), (99, false, 368), (100, false, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse243_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf487 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse243)
    (cert := [(0, true, 96), (1, true, 16), (2, true, 16), (3, true, 16), (4, true, 16), (5, true, 16), (6, true, 16), (7, true, 16), (8, true, 16), (9, true, 16), (11, true, 16), (13, true, 16), (15, true, 11), (17, true, 11), (18, true, 11), (20, true, 16), (21, true, 16), (23, true, 16), (25, true, 16), (26, true, 32), (29, true, 160), (30, true, 96), (31, true, 80), (32, true, 16), (33, true, 16), (34, true, 368), (35, true, 16), (36, true, 11), (39, true, 16), (40, true, 16), (41, true, 11), (42, true, 5), (43, true, 6), (44, true, 16), (45, true, 16), (46, true, 16), (47, true, 16), (48, true, 32), (49, true, 5), (50, true, 6), (51, true, 64), (53, true, 11), (54, true, 11), (56, true, 16), (57, true, 16), (58, true, 16), (59, true, 16), (60, true, 32), (63, true, 27), (64, true, 16), (65, true, 5), (66, true, 5), (68, true, 17), (71, true, 6), (73, true, 5), (74, true, 10), (76, true, 12), (77, true, 5), (79, true, 1), (80, true, 16), (81, true, 16), (82, true, 32), (83, true, 16), (84, true, 16), (85, true, 32), (86, true, 16), (87, true, 32), (88, true, 32), (89, true, 3), (90, true, 5), (91, true, 96), (92, true, 16), (93, true, 96), (94, true, 16), (95, true, 16), (96, true, 256), (97, true, 32), (98, false, 80), (99, false, 368), (100, true, 32), (101, false, 64)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse243_subset r hr


end ProofLab.Erdos1011N41
