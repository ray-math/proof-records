import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse142

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf284 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1452, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1452, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse142)
    (cert := [(1, true, 22), (2, true, 22), (5, true, 22), (6, true, 22), (9, true, 22), (11, true, 22), (12, true, 22), (14, true, 22), (18, true, 6), (19, true, 22), (20, true, 4), (21, true, 2), (22, true, 11), (25, true, 11), (26, true, 11), (28, true, 6), (29, true, 6), (32, true, 6), (33, true, 2), (35, true, 4), (37, true, 14), (38, true, 14), (39, true, 178), (41, true, 200), (43, true, 22), (46, true, 6), (47, true, 22), (48, true, 22), (49, true, 11), (52, true, 11), (54, true, 11), (56, true, 6), (57, true, 6), (59, true, 6), (60, true, 6), (61, true, 28), (62, true, 11), (65, true, 11), (66, true, 11), (67, true, 22), (68, true, 6), (69, true, 6), (70, true, 6), (71, true, 6), (72, true, 28), (73, true, 22), (74, true, 22), (75, true, 22), (76, true, 11), (77, true, 22), (79, true, 6), (80, true, 22), (81, true, 11), (83, true, 11), (84, true, 22), (88, true, 6), (89, true, 6), (90, true, 28), (91, true, 6), (92, true, 6), (93, true, 28), (94, true, 28), (97, true, 6), (98, true, 5), (99, true, 22), (100, true, 200), (102, true, 22), (103, true, 22), (105, true, 22), (106, false, 178), (109, true, 200), (110, true, 22), (112, false, 28), (113, false, 6), (114, false, 22), (116, true, 22), (117, true, 66), (118, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse142_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf285 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1452, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1270, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1452, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1270, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse142)
    (cert := [(0, true, 18), (1, true, 18), (3, true, 4), (4, true, 14), (5, true, 122), (7, true, 118), (8, true, 18), (9, true, 18), (10, true, 18), (11, true, 18), (13, true, 18), (14, true, 18), (15, true, 122), (16, true, 18), (17, true, 2), (21, true, 2), (23, true, 18), (24, true, 18), (27, true, 18), (28, true, 2), (30, true, 2), (31, true, 2), (34, true, 2), (36, true, 10), (38, true, 10), (39, true, 220), (40, true, 18), (41, true, 238), (42, true, 18), (43, true, 18), (44, true, 18), (45, true, 122), (46, true, 2), (49, true, 4), (50, true, 14), (51, true, 18), (53, true, 104), (55, true, 18), (56, true, 2), (57, true, 2), (58, true, 2), (60, true, 2), (61, true, 20), (63, true, 18), (64, true, 18), (66, true, 18), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 20), (78, true, 36), (79, true, 2), (80, true, 36), (82, true, 18), (85, true, 36), (86, true, 18), (87, true, 2), (89, true, 2), (90, true, 20), (91, true, 2), (92, true, 2), (93, true, 20), (94, true, 20), (95, true, 1), (96, true, 8), (99, true, 18), (100, true, 238), (101, true, 18), (102, true, 18), (103, true, 14), (104, true, 140), (106, false, 220), (109, true, 256), (110, true, 36), (111, true, 140), (112, false, 20), (113, false, 2), (115, false, 140), (116, false, 104)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse142_subset r hr


end ProofLab.Erdos1011N41
