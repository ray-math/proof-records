import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse136

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf272 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse136)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (6, true, 12), (9, true, 12), (11, true, 12), (12, true, 12), (13, true, 12), (14, true, 10), (16, true, 12), (17, true, 12), (21, true, 12), (22, true, 10), (23, true, 12), (24, true, 2), (25, true, 8), (26, true, 12), (27, true, 6), (28, true, 4), (35, true, 2), (36, true, 12), (38, true, 8), (39, true, 12), (42, true, 12), (43, true, 12), (45, true, 384), (48, true, 22), (49, true, 22), (51, true, 22), (57, true, 4), (58, true, 18), (59, true, 2), (60, true, 12), (61, true, 8), (62, true, 10), (63, true, 12), (65, true, 6), (66, true, 12), (67, true, 4), (72, true, 12), (73, true, 10), (76, true, 44), (80, true, 44), (82, true, 22), (84, true, 44), (86, true, 22), (90, true, 22), (94, true, 22), (96, true, 22), (98, true, 22), (100, true, 11), (101, true, 12), (103, true, 12), (104, true, 12), (105, true, 12), (106, true, 12), (111, true, 24), (114, true, 12), (115, false, 384)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse136_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf273 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse136)
    (cert := [(0, true, 10), (3, true, 10), (4, true, 80), (5, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (13, true, 10), (15, true, 6), (18, true, 4), (19, true, 2), (20, true, 2), (21, true, 10), (24, true, 10), (28, true, 10), (29, true, 4), (30, true, 4), (31, true, 2), (32, true, 2), (33, true, 4), (34, true, 10), (37, true, 4), (39, true, 10), (40, true, 154), (41, true, 46), (42, true, 10), (43, true, 210), (44, true, 4), (46, true, 60), (47, true, 70), (49, true, 10), (50, true, 10), (52, true, 4), (53, true, 4), (54, true, 4), (55, true, 4), (56, true, 14), (59, true, 10), (64, true, 10), (66, true, 10), (68, true, 4), (69, true, 4), (70, true, 4), (71, true, 4), (74, true, 14), (75, true, 20), (77, true, 4), (78, true, 10), (79, true, 10), (81, true, 10), (83, true, 10), (84, true, 10), (85, true, 10), (87, true, 4), (88, true, 4), (89, true, 14), (91, true, 4), (92, true, 4), (93, true, 14), (95, true, 14), (97, true, 14), (99, true, 2), (100, true, 3), (101, true, 10), (102, true, 164), (103, true, 10), (104, true, 56), (105, true, 10), (108, false, 154), (109, false, 46), (111, true, 220), (112, false, 4), (114, true, 10), (115, true, 60), (117, false, 80)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse136_subset r hr


end ProofLab.Erdos1011N41
