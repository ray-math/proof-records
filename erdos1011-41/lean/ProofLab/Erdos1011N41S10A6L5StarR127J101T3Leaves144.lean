import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse144

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf288 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1452, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1270, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1452, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1270, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse144)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 10), (11, true, 12), (12, true, 12), (15, true, 12), (16, true, 6), (17, true, 4), (18, true, 12), (19, true, 10), (20, true, 12), (21, true, 2), (22, true, 8), (28, true, 2), (29, true, 12), (30, true, 8), (33, true, 12), (34, true, 12), (35, true, 12), (36, true, 12), (39, true, 338), (43, true, 22), (45, true, 22), (47, true, 22), (52, true, 12), (54, true, 10), (55, true, 6), (56, true, 12), (57, true, 4), (58, true, 2), (59, true, 12), (60, true, 8), (61, true, 10), (62, true, 12), (67, true, 10), (68, true, 12), (72, true, 44), (76, true, 44), (77, true, 22), (79, true, 44), (81, true, 22), (85, true, 22), (89, true, 22), (91, true, 4), (92, true, 18), (93, true, 11), (95, true, 12), (96, true, 12), (97, true, 12), (98, true, 12), (102, true, 12), (103, true, 24), (104, true, 12), (105, false, 22), (109, false, 338)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse144_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf289 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1452, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1270, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1452, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1270, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse144)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (13, true, 2), (14, true, 2), (15, true, 1), (19, true, 1), (20, true, 1), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 4), (31, true, 38), (32, true, 2), (33, true, 40), (34, true, 18), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (40, true, 18), (41, true, 16), (42, true, 1), (44, true, 1), (46, true, 1), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (53, true, 4), (56, true, 1), (58, true, 1), (61, true, 1), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (69, true, 4), (70, true, 2), (71, true, 1), (73, true, 2), (74, true, 1), (75, true, 2), (78, true, 1), (80, true, 2), (82, true, 2), (83, true, 2), (84, true, 4), (86, true, 2), (87, true, 2), (88, true, 4), (90, true, 4), (94, true, 1), (95, true, 2), (96, true, 40), (97, true, 2), (98, true, 2), (99, false, 38), (102, true, 42), (103, true, 20), (104, true, 4), (105, false, 4), (106, false, 2), (109, true, 18), (110, false, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse144_subset r hr


end ProofLab.Erdos1011N41
