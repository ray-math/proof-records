import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse250

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf500 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse250)
    (cert := [(0, true, 20), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (14, true, 2), (16, true, 1), (18, true, 1), (19, true, 1), (21, true, 2), (22, true, 2), (24, true, 2), (26, true, 2), (28, true, 4), (30, true, 60), (31, true, 22), (32, true, 20), (33, true, 1), (34, true, 2), (38, true, 2), (39, true, 2), (41, true, 2), (42, true, 1), (43, true, 1), (44, true, 40), (45, true, 38), (47, true, 1), (48, true, 1), (50, true, 2), (54, true, 2), (56, true, 2), (58, true, 2), (60, true, 2), (62, true, 4), (64, true, 1), (66, true, 1), (67, true, 1), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (73, true, 4), (74, true, 1), (75, true, 2), (78, true, 2), (79, true, 1), (80, true, 2), (82, true, 1), (84, true, 2), (85, true, 2), (86, true, 2), (89, true, 4), (90, true, 2), (92, true, 2), (94, true, 4), (97, true, 2), (98, true, 4), (100, true, 4), (102, true, 1), (103, true, 22), (104, true, 2), (105, true, 22), (107, true, 2), (108, true, 2), (109, true, 82), (110, true, 1), (111, false, 20), (112, true, 2), (116, true, 2), (117, true, 2), (118, true, 41), (120, true, 2), (121, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse250_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf501 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse250)
    (cert := [(0, true, 22), (1, true, 2), (3, true, 2), (4, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (13, true, 2), (14, true, 2), (15, true, 1), (17, true, 1), (19, true, 1), (20, true, 2), (23, true, 2), (25, true, 2), (27, true, 2), (29, true, 4), (30, true, 22), (32, true, 20), (35, true, 2), (36, true, 2), (37, true, 1), (40, true, 42), (41, true, 2), (42, true, 2), (46, true, 2), (47, true, 1), (49, true, 1), (50, true, 2), (51, true, 22), (52, true, 42), (53, true, 2), (55, true, 40), (57, true, 2), (59, true, 2), (61, true, 2), (63, true, 4), (65, true, 1), (66, true, 1), (67, true, 1), (68, true, 2), (69, true, 2), (70, true, 2), (72, true, 2), (73, true, 4), (75, true, 1), (76, true, 2), (77, true, 2), (80, true, 2), (81, true, 1), (82, true, 2), (83, true, 1), (85, true, 2), (87, true, 2), (88, true, 4), (91, true, 2), (93, true, 2), (95, true, 4), (96, true, 2), (99, true, 4), (101, true, 4), (102, true, 1), (103, true, 22), (105, true, 22), (106, true, 2), (107, true, 2), (109, true, 22), (111, false, 20), (116, true, 42), (117, true, 66), (118, true, 1), (120, true, 5), (121, true, 2), (122, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse250_subset r hr


end ProofLab.Erdos1011N41
