import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse139

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf278 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1452, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1452, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse139)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (10, true, 2), (11, true, 2), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 2), (17, true, 2), (19, true, 2), (21, true, 2), (22, true, 4), (26, true, 38), (27, true, 40), (28, true, 16), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 14), (36, true, 1), (37, true, 1), (38, true, 2), (39, true, 2), (40, true, 1), (41, true, 11), (42, true, 1), (43, true, 2), (44, true, 2), (45, true, 2), (47, true, 2), (48, true, 4), (49, true, 1), (50, true, 1), (51, true, 1), (52, true, 1), (53, true, 2), (54, true, 1), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 4), (60, true, 1), (61, true, 2), (62, true, 2), (64, true, 3), (65, true, 1), (66, true, 2), (67, true, 2), (68, true, 2), (69, true, 4), (70, true, 2), (72, true, 2), (73, true, 4), (74, true, 4), (75, true, 1), (78, true, 2), (79, true, 40), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 2), (84, false, 38), (87, true, 40), (88, true, 18), (89, true, 2), (90, false, 4), (91, false, 2), (92, false, 2), (93, true, 4), (96, true, 16), (98, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse139_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf279 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1452, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1452, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse139)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (8, true, 2), (9, true, 4), (10, true, 22), (11, true, 6), (12, true, 11), (13, true, 11), (14, true, 11), (16, true, 6), (18, true, 6), (20, true, 6), (21, true, 6), (23, true, 10), (24, true, 2), (25, true, 16), (26, true, 178), (27, true, 200), (29, true, 22), (30, true, 22), (31, true, 6), (33, true, 22), (34, true, 22), (35, true, 11), (37, true, 11), (38, true, 11), (40, true, 11), (42, true, 11), (43, true, 6), (44, true, 6), (46, true, 6), (47, true, 6), (48, true, 28), (49, true, 11), (50, true, 11), (51, true, 11), (52, true, 11), (53, true, 22), (54, true, 11), (55, true, 6), (56, true, 6), (57, true, 6), (58, true, 6), (59, true, 28), (60, true, 11), (61, true, 22), (62, true, 6), (63, true, 22), (64, true, 11), (65, true, 11), (66, true, 22), (67, true, 6), (68, true, 6), (69, true, 28), (71, true, 6), (72, true, 6), (73, true, 28), (74, true, 28), (76, true, 6), (77, true, 5), (78, true, 22), (79, true, 200), (80, true, 22), (81, true, 22), (82, true, 22), (83, true, 22), (84, false, 178), (87, true, 200), (88, true, 22), (89, true, 22), (90, false, 28), (91, false, 6), (92, false, 22), (93, true, 44), (96, true, 22), (98, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse139_subset r hr


end ProofLab.Erdos1011N41
