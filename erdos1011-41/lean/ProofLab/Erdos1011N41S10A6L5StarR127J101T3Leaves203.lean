import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse203

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf406 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse203)
    (cert := [(0, true, 474), (1, true, 24), (3, true, 24), (4, true, 24), (5, true, 24), (6, true, 24), (7, true, 24), (8, true, 22), (10, true, 14), (11, true, 8), (12, true, 24), (14, true, 24), (15, true, 24), (16, true, 22), (18, true, 22), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 16), (23, true, 22), (27, true, 46), (28, true, 666), (29, true, 450), (30, true, 24), (31, true, 24), (32, true, 22), (33, true, 24), (34, true, 2), (35, true, 24), (36, true, 24), (37, true, 24), (38, true, 24), (39, true, 474), (40, true, 24), (41, true, 22), (42, true, 24), (43, true, 24), (44, true, 22), (45, true, 22), (46, true, 22), (47, true, 46), (49, true, 24), (50, true, 192), (54, true, 24), (56, true, 24), (57, true, 22), (58, true, 22), (59, true, 22), (60, true, 22), (62, true, 46), (65, true, 24), (66, true, 24), (67, true, 22), (70, true, 48), (71, true, 24), (74, true, 48), (75, true, 22), (76, true, 22), (78, true, 46), (79, true, 22), (80, true, 22), (82, true, 46), (83, true, 22), (84, true, 46), (85, true, 46), (88, true, 11), (89, true, 1), (92, true, 450), (93, true, 24), (94, true, 474), (95, true, 24), (96, true, 24), (97, true, 24), (98, true, 666), (100, true, 522), (101, false, 450), (104, false, 24), (107, true, 2), (108, true, 24), (109, true, 48), (110, true, 48), (111, false, 192)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse203_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf407 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse203)
    (cert := [(0, true, 45), (1, true, 6), (2, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 1), (9, true, 1), (12, true, 3), (13, true, 3), (15, true, 3), (16, true, 1), (17, true, 1), (20, true, 1), (24, true, 1), (25, true, 5), (26, true, 2), (28, true, 45), (29, true, 39), (30, true, 6), (31, true, 3), (32, true, 1), (33, true, 3), (34, true, 5), (35, true, 3), (37, true, 6), (38, true, 6), (39, true, 45), (40, true, 6), (41, true, 1), (42, true, 6), (43, true, 6), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 7), (48, true, 3), (51, true, 6), (52, true, 6), (53, true, 3), (55, true, 3), (57, true, 1), (58, true, 1), (59, true, 1), (61, true, 1), (62, true, 7), (63, true, 3), (64, true, 3), (65, true, 3), (67, true, 1), (68, true, 6), (69, true, 3), (72, true, 6), (73, true, 3), (75, true, 1), (77, true, 1), (78, true, 7), (79, true, 1), (81, true, 1), (82, true, 7), (83, true, 1), (84, true, 7), (86, true, 3), (87, true, 4), (90, true, 1), (91, true, 2), (92, true, 39), (93, true, 6), (94, true, 45), (95, true, 6), (96, true, 6), (98, true, 45), (100, true, 57), (101, false, 39), (107, true, 5), (108, true, 3), (109, true, 9), (110, true, 12), (111, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse203_subset r hr


end ProofLab.Erdos1011N41
