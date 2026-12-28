import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse222

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf444 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse222)
    (cert := [(0, true, 6), (3, true, 6), (4, true, 2), (5, true, 6), (6, true, 6), (7, true, 4), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (15, true, 4), (16, true, 4), (17, true, 4), (22, true, 6), (23, true, 12), (24, true, 24), (25, true, 6), (26, true, 10), (27, true, 4), (30, true, 6), (31, true, 4), (32, true, 18), (33, true, 2), (34, true, 2), (36, true, 4), (37, true, 6), (38, true, 26), (44, true, 6), (45, true, 6), (47, true, 4), (49, true, 6), (50, true, 6), (51, true, 4), (53, true, 4), (59, true, 6), (60, true, 2), (61, true, 6), (62, true, 2), (64, true, 4), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 6), (71, true, 2), (73, true, 2), (76, true, 6), (79, true, 6), (81, true, 6), (82, true, 6), (84, true, 1), (86, true, 2), (87, true, 4), (88, true, 6), (89, true, 6), (90, true, 6), (93, true, 32), (94, true, 42), (95, true, 10), (96, false, 6), (97, false, 18), (99, true, 6), (100, false, 4), (101, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse222_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf445 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse222)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 1), (16, true, 1), (17, true, 1), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 4), (23, true, 16), (24, true, 46), (25, true, 2), (26, true, 2), (28, true, 2), (29, true, 2), (30, true, 14), (31, true, 1), (32, true, 26), (33, true, 1), (35, true, 1), (37, true, 2), (38, true, 44), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 4), (45, true, 2), (46, true, 20), (47, true, 1), (48, true, 18), (51, true, 1), (52, true, 1), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 4), (61, true, 2), (62, true, 1), (63, true, 2), (64, true, 1), (65, true, 1), (66, true, 1), (70, true, 1), (72, true, 2), (74, true, 2), (75, true, 2), (76, true, 4), (77, true, 2), (78, true, 2), (79, true, 4), (80, true, 2), (81, true, 4), (83, true, 4), (85, true, 1), (88, true, 2), (89, true, 2), (90, true, 2), (93, true, 46), (94, true, 64), (95, true, 2), (96, false, 14), (97, false, 26), (98, false, 2), (99, true, 22), (100, true, 2), (101, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse222_subset r hr


end ProofLab.Erdos1011N41
