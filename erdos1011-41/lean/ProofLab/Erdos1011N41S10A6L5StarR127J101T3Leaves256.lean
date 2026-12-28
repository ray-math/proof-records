import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse256

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf512 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse256)
    (cert := [(0, true, 22), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (11, true, 1), (12, true, 2), (14, true, 2), (16, true, 1), (17, true, 1), (19, true, 1), (22, true, 2), (23, true, 2), (25, true, 2), (27, true, 2), (29, true, 4), (31, true, 22), (32, true, 62), (33, true, 20), (34, true, 2), (35, true, 2), (38, true, 2), (39, true, 2), (41, true, 1), (42, true, 2), (44, true, 1), (45, true, 1), (46, true, 2), (47, true, 42), (48, true, 40), (53, true, 2), (55, true, 2), (57, true, 2), (59, true, 2), (61, true, 4), (63, true, 1), (65, true, 1), (67, true, 1), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 1), (73, true, 1), (75, true, 4), (76, true, 2), (78, true, 1), (79, true, 2), (81, true, 1), (82, true, 2), (83, true, 1), (85, true, 2), (87, true, 2), (89, true, 2), (91, true, 4), (92, true, 2), (94, true, 1), (95, true, 1), (96, true, 4), (98, true, 2), (100, true, 4), (102, true, 4), (104, true, 1), (105, true, 22), (107, true, 22), (108, true, 2), (109, true, 2), (110, true, 84), (111, true, 4), (112, false, 20), (116, true, 2), (117, true, 2), (118, true, 44), (119, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse256_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf513 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse256)
    (cert := [(0, true, 22), (1, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (11, true, 2), (13, true, 2), (14, true, 2), (15, true, 1), (18, true, 1), (20, true, 1), (21, true, 2), (24, true, 2), (26, true, 2), (28, true, 2), (30, true, 4), (33, true, 20), (35, true, 2), (36, true, 42), (37, true, 2), (39, true, 2), (40, true, 1), (42, true, 2), (43, true, 22), (44, true, 1), (45, true, 2), (46, true, 1), (49, true, 2), (50, true, 22), (51, true, 42), (52, true, 2), (54, true, 40), (56, true, 2), (58, true, 2), (60, true, 2), (62, true, 4), (64, true, 1), (66, true, 1), (68, true, 1), (69, true, 2), (70, true, 2), (71, true, 2), (74, true, 2), (75, true, 4), (77, true, 2), (78, true, 1), (79, true, 2), (80, true, 1), (81, true, 1), (82, true, 1), (84, true, 2), (85, true, 1), (86, true, 2), (88, true, 2), (90, true, 4), (93, true, 2), (95, true, 2), (97, true, 4), (99, true, 2), (101, true, 4), (103, true, 4), (104, true, 1), (105, true, 20), (106, true, 2), (107, true, 22), (108, true, 2), (109, true, 2), (111, true, 2), (112, false, 20), (113, true, 42), (116, true, 2), (117, true, 24), (118, true, 2), (119, true, 66), (120, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse256_subset r hr


end ProofLab.Erdos1011N41
