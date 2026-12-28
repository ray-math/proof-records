import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse37

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf74 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1452, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1452, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse37)
    (cert := [(0, true, 14), (1, true, 14), (3, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (9, true, 14), (10, true, 14), (11, true, 14), (15, true, 2), (17, true, 6), (18, true, 14), (19, true, 14), (20, true, 14), (21, true, 2), (22, true, 6), (23, true, 7), (25, true, 7), (26, true, 7), (29, true, 8), (30, true, 8), (33, true, 8), (35, true, 8), (37, true, 12), (38, true, 4), (39, true, 6), (40, true, 34), (41, true, 14), (42, true, 48), (43, true, 218), (44, true, 8), (45, true, 7), (47, true, 7), (48, true, 7), (49, true, 6), (50, true, 2), (51, true, 8), (52, true, 8), (53, true, 8), (54, true, 22), (56, true, 7), (58, true, 7), (59, true, 7), (60, true, 8), (61, true, 8), (62, true, 8), (63, true, 8), (64, true, 22), (65, true, 7), (66, true, 14), (70, true, 8), (71, true, 7), (74, true, 14), (75, true, 7), (76, true, 7), (77, true, 7), (78, true, 8), (79, true, 8), (80, true, 22), (81, true, 8), (82, true, 8), (83, true, 22), (84, true, 8), (85, true, 22), (86, true, 22), (87, true, 1), (88, true, 6), (90, true, 14), (91, true, 48), (92, true, 14), (93, true, 14), (94, true, 14), (96, true, 42), (97, false, 34), (100, true, 62), (101, false, 218), (103, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse37_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf75 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1452, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(749, (1 : Int))], some (1 : Int), none⟩, ⟨[(1318, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(1324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1452, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(749, (1 : Int))], some (1 : Int), none⟩, ⟨[(1318, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse37)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (4, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (9, true, 14), (10, true, 14), (11, true, 14), (12, true, 14), (13, true, 14), (14, true, 14), (15, true, 2), (16, true, 6), (22, true, 8), (24, true, 7), (25, true, 7), (27, true, 7), (28, true, 8), (31, true, 8), (32, true, 4), (34, true, 4), (35, true, 6), (36, true, 2), (38, true, 14), (39, true, 8), (40, true, 34), (41, true, 14), (42, true, 48), (43, true, 218), (44, true, 8), (45, true, 7), (46, true, 7), (48, true, 7), (50, true, 8), (51, true, 8), (52, true, 8), (53, true, 8), (54, true, 22), (55, true, 7), (57, true, 7), (59, true, 7), (60, true, 8), (61, true, 8), (62, true, 8), (63, true, 8), (64, true, 22), (67, true, 7), (68, true, 14), (69, true, 6), (70, true, 2), (72, true, 7), (73, true, 14), (75, true, 14), (77, true, 7), (78, true, 8), (79, true, 8), (80, true, 22), (81, true, 8), (82, true, 8), (83, true, 22), (84, true, 8), (85, true, 22), (86, true, 22), (87, true, 1), (88, true, 6), (89, true, 14), (90, true, 14), (91, true, 34), (92, true, 14), (93, true, 14), (95, true, 42), (97, false, 34), (100, true, 62), (101, false, 218), (106, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse37_subset r hr


end ProofLab.Erdos1011N41
