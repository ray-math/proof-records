import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse138

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf276 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1452, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1452, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse138)
    (cert := [(1, true, 12), (2, true, 54), (3, true, 54), (5, true, 230), (6, true, 54), (7, true, 42), (8, true, 54), (9, true, 54), (10, true, 54), (11, true, 54), (12, true, 6), (13, true, 54), (14, true, 6), (16, true, 26), (18, true, 28), (19, true, 28), (20, true, 26), (22, true, 54), (23, true, 6), (25, true, 6), (29, true, 6), (32, true, 6), (34, true, 12), (35, true, 48), (36, true, 306), (37, true, 108), (38, true, 360), (39, true, 54), (40, true, 54), (41, true, 54), (42, true, 6), (44, true, 54), (45, true, 54), (46, true, 176), (49, true, 54), (50, true, 6), (51, true, 6), (52, true, 6), (53, true, 6), (54, true, 60), (55, true, 54), (58, true, 54), (59, true, 54), (60, true, 284), (61, true, 54), (62, true, 230), (63, true, 54), (64, true, 54), (65, true, 54), (66, true, 6), (67, true, 6), (68, true, 6), (69, true, 6), (70, true, 60), (71, true, 108), (74, true, 6), (75, true, 108), (78, true, 40), (79, true, 14), (81, true, 108), (82, true, 54), (85, true, 6), (86, true, 6), (87, true, 60), (88, true, 6), (89, true, 6), (90, true, 60), (91, true, 60), (93, true, 6), (94, true, 21), (95, true, 42), (96, true, 54), (97, true, 360), (98, true, 54), (99, true, 54), (100, true, 54), (101, true, 54), (102, false, 306), (105, true, 468), (106, true, 108), (107, true, 54), (108, false, 60), (109, false, 6), (110, false, 54), (111, true, 676), (112, false, 54), (114, false, 176)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse138_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf277 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1452, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(1452, (1 : Int))], some (1 : Int), none⟩, ⟨[(878, (1 : Int))], none, some (0 : Int)⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(948, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse138)
    (cert := [(0, true, 22), (1, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (8, true, 22), (10, true, 22), (11, true, 22), (12, true, 8), (13, true, 22), (15, true, 8), (17, true, 22), (19, true, 22), (21, true, 22), (24, true, 8), (26, true, 6), (27, true, 2), (28, true, 2), (30, true, 6), (31, true, 8), (33, true, 18), (35, true, 12), (36, true, 208), (37, true, 88), (38, true, 230), (39, true, 22), (40, true, 22), (41, true, 22), (42, true, 8), (43, true, 22), (45, true, 22), (47, true, 22), (48, true, 66), (50, true, 8), (51, true, 8), (52, true, 8), (53, true, 8), (54, true, 30), (56, true, 22), (57, true, 22), (64, true, 22), (66, true, 8), (67, true, 8), (68, true, 8), (69, true, 8), (70, true, 30), (72, true, 22), (73, true, 22), (74, true, 8), (76, true, 22), (77, true, 22), (79, true, 22), (80, true, 44), (83, true, 22), (84, true, 2), (85, true, 6), (86, true, 8), (87, true, 30), (88, true, 8), (89, true, 8), (90, true, 30), (91, true, 30), (92, true, 4), (94, true, 7), (96, true, 22), (97, true, 230), (98, true, 22), (99, true, 22), (101, true, 22), (102, false, 208), (105, true, 318), (106, true, 44), (107, true, 22), (108, false, 30), (109, false, 8), (110, false, 22), (114, true, 22), (115, false, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse138_subset r hr


end ProofLab.Erdos1011N41
