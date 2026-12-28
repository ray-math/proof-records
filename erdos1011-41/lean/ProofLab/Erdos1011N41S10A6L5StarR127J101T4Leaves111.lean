import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse111

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf222 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse111)
    (cert := [(0, true, 48), (1, true, 48), (2, true, 48), (5, true, 48), (6, true, 48), (7, true, 48), (20, true, 27), (21, true, 21), (22, true, 6), (24, true, 27), (29, true, 40), (33, true, 48), (34, true, 48), (35, true, 48), (36, true, 48), (38, true, 48), (39, true, 48), (42, true, 48), (43, true, 6), (44, true, 21), (45, true, 48), (46, true, 48), (47, true, 27), (49, true, 27), (52, true, 48), (56, true, 40), (59, true, 27), (61, true, 27), (63, true, 27), (67, true, 8), (68, true, 32), (70, true, 42), (71, true, 9), (73, true, 15), (74, true, 9), (76, true, 48), (77, true, 27), (78, true, 6), (79, true, 21), (80, true, 21), (81, true, 21), (82, true, 12), (84, true, 6), (85, true, 32), (87, true, 8), (89, true, 16), (91, true, 8), (92, true, 16), (107, true, 40), (108, true, 3), (109, true, 16), (110, true, 5), (112, true, 48), (113, true, 48), (114, true, 48), (115, true, 48), (116, true, 48), (118, false, 40), (120, true, 144), (122, true, 48), (123, true, 48), (124, true, 96), (125, true, 96), (126, true, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse111_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf223 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], none, some (0 : Int)⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse111)
    (cert := [(3, true, 10), (4, true, 11), (6, true, 11), (7, true, 10), (8, true, 10), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 5), (21, true, 5), (23, true, 5), (25, true, 1), (26, true, 1), (27, true, 1), (28, true, 10), (30, true, 1), (31, true, 1), (32, true, 30), (37, true, 1), (40, true, 1), (41, true, 1), (44, true, 5), (48, true, 5), (50, true, 5), (51, true, 1), (53, true, 1), (54, true, 1), (55, true, 10), (57, true, 1), (58, true, 5), (60, true, 5), (62, true, 5), (64, true, 1), (65, true, 1), (66, true, 1), (67, true, 10), (69, true, 1), (70, true, 10), (72, true, 5), (75, true, 5), (76, true, 10), (79, true, 5), (80, true, 5), (81, true, 5), (83, true, 1), (86, true, 10), (88, true, 1), (90, true, 10), (93, true, 1), (94, true, 11), (95, true, 11), (96, true, 11), (97, true, 11), (98, true, 11), (99, true, 41), (100, true, 11), (101, true, 11), (102, true, 11), (103, true, 11), (104, true, 11), (105, true, 11), (106, true, 10), (109, true, 5), (111, true, 11), (112, true, 11), (113, true, 40), (114, true, 10), (115, true, 11), (116, true, 10), (117, true, 1), (118, true, 152), (119, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse111_subset r hr


end ProofLab.Erdos1011N41
