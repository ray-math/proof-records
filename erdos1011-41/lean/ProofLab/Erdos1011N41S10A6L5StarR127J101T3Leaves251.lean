import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse251

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf502 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse251)
    (cert := [(0, true, 450), (1, true, 24), (2, true, 24), (4, true, 24), (5, true, 24), (6, true, 24), (7, true, 22), (9, true, 22), (10, true, 24), (11, true, 24), (13, true, 24), (15, true, 22), (16, true, 2), (17, true, 20), (19, true, 18), (20, true, 4), (21, true, 22), (23, true, 6), (24, true, 40), (25, true, 642), (26, true, 450), (27, true, 426), (28, true, 24), (29, true, 24), (30, true, 24), (31, true, 24), (32, true, 22), (33, true, 24), (34, true, 2), (35, true, 24), (36, true, 24), (37, true, 24), (38, true, 22), (39, true, 24), (40, true, 24), (41, true, 24), (42, true, 22), (43, true, 22), (44, true, 22), (45, true, 46), (47, true, 24), (48, true, 192), (53, true, 24), (55, true, 24), (56, true, 22), (57, true, 22), (58, true, 22), (59, true, 22), (61, true, 46), (64, true, 48), (65, true, 22), (69, true, 48), (70, true, 24), (73, true, 48), (74, true, 24), (75, true, 22), (76, true, 22), (78, true, 46), (79, true, 22), (80, true, 22), (82, true, 46), (83, true, 20), (84, true, 2), (85, true, 46), (86, true, 46), (89, true, 11), (90, true, 1), (93, true, 450), (94, true, 450), (95, true, 24), (96, true, 24), (97, true, 24), (98, true, 1092), (99, true, 24), (100, false, 426), (105, true, 24), (106, true, 24), (109, true, 48), (110, true, 2), (111, true, 72), (112, false, 192)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse251_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf503 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse251)
    (cert := [(0, true, 45), (1, true, 6), (2, true, 6), (3, true, 6), (5, true, 6), (6, true, 6), (7, true, 1), (8, true, 1), (10, true, 3), (11, true, 3), (12, true, 3), (14, true, 1), (16, true, 1), (18, true, 1), (21, true, 1), (22, true, 2), (23, true, 5), (26, true, 45), (27, true, 39), (28, true, 3), (29, true, 6), (32, true, 1), (33, true, 6), (34, true, 5), (35, true, 3), (36, true, 3), (37, true, 6), (38, true, 1), (39, true, 6), (40, true, 6), (41, true, 6), (42, true, 1), (43, true, 1), (44, true, 1), (45, true, 7), (46, true, 3), (49, true, 6), (50, true, 45), (51, true, 6), (52, true, 3), (54, true, 3), (56, true, 1), (57, true, 1), (58, true, 1), (60, true, 1), (61, true, 7), (62, true, 6), (63, true, 3), (65, true, 1), (66, true, 3), (67, true, 3), (68, true, 3), (71, true, 3), (72, true, 6), (75, true, 1), (77, true, 1), (78, true, 7), (79, true, 1), (81, true, 1), (82, true, 7), (83, true, 1), (85, true, 7), (87, true, 3), (88, true, 4), (91, true, 1), (92, true, 2), (93, true, 45), (94, true, 45), (95, true, 6), (96, true, 6), (97, true, 6), (98, true, 45), (99, true, 3), (100, false, 39), (106, true, 6), (107, true, 3), (109, true, 6), (110, true, 5), (111, true, 18), (112, true, 57)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse251_subset r hr


end ProofLab.Erdos1011N41
