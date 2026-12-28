import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse39

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf78 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1452, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1452, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse39)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (9, true, 2), (10, true, 2), (13, true, 2), (15, true, 2), (16, true, 2), (18, true, 1), (21, true, 1), (23, true, 1), (25, true, 1), (27, true, 1), (29, true, 1), (32, true, 1), (35, true, 1), (37, true, 1), (39, true, 1), (40, true, 2), (42, true, 5), (43, true, 2), (44, true, 7), (45, true, 29), (49, true, 1), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 1), (55, true, 1), (57, true, 1), (61, true, 1), (63, true, 1), (65, true, 1), (67, true, 1), (69, true, 3), (70, true, 1), (73, true, 1), (75, true, 1), (78, true, 1), (80, true, 1), (82, true, 1), (84, true, 1), (86, true, 3), (87, true, 1), (88, true, 2), (91, true, 1), (92, true, 2), (93, true, 1), (96, true, 1), (98, true, 2), (100, true, 1), (102, true, 1), (103, true, 3), (105, true, 1), (107, true, 1), (109, true, 3), (111, true, 1), (113, true, 3), (115, true, 3), (118, true, 1), (119, true, 2), (120, true, 7), (121, true, 2), (122, false, 5), (125, true, 9), (126, false, 29), (129, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse39_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf79 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse39)
    (cert := [(0, true, 42), (1, true, 42), (2, true, 42), (3, true, 42), (4, true, 42), (5, true, 12), (6, true, 42), (7, true, 30), (8, true, 42), (9, true, 42), (10, true, 42), (11, true, 40), (12, true, 42), (14, true, 42), (17, true, 82), (19, true, 40), (20, true, 42), (22, true, 42), (24, true, 14), (25, true, 42), (26, true, 14), (27, true, 42), (28, true, 14), (30, true, 82), (31, true, 38), (32, true, 2), (33, true, 42), (34, true, 82), (36, true, 82), (38, true, 4), (41, true, 160), (42, true, 1230), (43, true, 42), (44, true, 1842), (46, true, 944), (47, true, 902), (48, true, 82), (54, true, 56), (56, true, 56), (58, true, 56), (59, true, 570), (60, true, 82), (62, true, 82), (64, true, 82), (66, true, 82), (68, true, 164), (70, true, 42), (71, true, 14), (72, true, 42), (74, true, 14), (75, true, 42), (76, true, 14), (77, true, 82), (79, true, 82), (81, true, 82), (83, true, 82), (85, true, 164), (89, true, 138), (90, true, 82), (94, true, 138), (95, true, 30), (97, true, 138), (99, true, 30), (101, true, 82), (102, true, 82), (103, true, 164), (104, true, 82), (106, true, 82), (108, true, 164), (110, true, 82), (112, true, 164), (114, true, 164), (116, true, 15), (117, true, 26), (119, true, 944), (120, true, 1272), (121, true, 42), (122, false, 1230), (125, true, 1884), (126, true, 944), (128, false, 902), (129, false, 570)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse39_subset r hr


end ProofLab.Erdos1011N41
