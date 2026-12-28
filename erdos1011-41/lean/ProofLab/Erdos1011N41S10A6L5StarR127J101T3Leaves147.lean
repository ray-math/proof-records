import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse147

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf294 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse147)
    (cert := [(0, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 6), (9, true, 6), (11, true, 11), (12, true, 11), (14, true, 11), (15, true, 4), (16, true, 2), (17, true, 6), (18, true, 6), (19, true, 6), (20, true, 4), (21, true, 8), (22, true, 16), (23, true, 178), (24, true, 22), (25, true, 22), (26, true, 6), (27, true, 11), (29, true, 11), (31, true, 11), (33, true, 6), (34, true, 6), (35, true, 6), (36, true, 6), (37, true, 28), (38, true, 11), (41, true, 11), (42, true, 11), (43, true, 6), (44, true, 6), (45, true, 6), (46, true, 6), (48, true, 28), (49, true, 11), (51, true, 22), (52, true, 6), (54, true, 22), (55, true, 11), (57, true, 11), (58, true, 22), (59, true, 6), (60, true, 6), (61, true, 28), (62, true, 6), (63, true, 6), (64, true, 28), (65, true, 22), (66, true, 22), (67, true, 200), (68, true, 22), (69, true, 22), (70, true, 22), (71, true, 22), (72, true, 22), (73, true, 22), (86, true, 28), (87, true, 3), (88, true, 8), (89, true, 22), (90, true, 200), (91, true, 22), (92, true, 22), (94, false, 178), (98, true, 22), (99, true, 22), (100, false, 28), (101, true, 370)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse147_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf295 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse147)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (10, true, 1), (13, true, 1), (14, true, 1), (21, true, 2), (23, true, 6), (25, true, 2), (28, true, 1), (30, true, 1), (32, true, 1), (37, true, 2), (39, true, 1), (40, true, 1), (42, true, 1), (47, true, 2), (49, true, 1), (50, true, 2), (53, true, 2), (55, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (61, true, 2), (64, true, 2), (74, true, 2), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 8), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 2), (88, true, 1), (89, true, 2), (90, true, 8), (91, true, 2), (92, true, 2), (93, true, 2), (94, false, 6), (99, true, 2), (100, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse147_subset r hr


end ProofLab.Erdos1011N41
