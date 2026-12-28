import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse43

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf86 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse43)
    (cert := [(0, true, 4), (1, true, 4), (3, true, 4), (5, true, 4), (7, true, 4), (8, true, 56), (10, true, 66), (11, true, 4), (13, true, 10), (14, true, 4), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (23, true, 14), (25, true, 14), (26, true, 4), (27, true, 4), (28, true, 6), (29, true, 4), (30, true, 4), (31, true, 8), (32, true, 8), (33, true, 8), (36, true, 22), (37, true, 106), (38, true, 62), (39, true, 62), (41, true, 164), (45, true, 234), (46, true, 8), (47, true, 14), (48, true, 14), (49, true, 14), (51, true, 8), (52, true, 8), (53, true, 8), (54, true, 8), (55, true, 22), (57, true, 4), (58, true, 4), (59, true, 6), (60, true, 4), (61, true, 10), (63, true, 14), (64, true, 8), (65, true, 62), (66, true, 226), (67, true, 56), (68, true, 8), (69, true, 8), (70, true, 8), (71, true, 22), (72, true, 4), (73, true, 24), (75, true, 8), (76, true, 4), (77, true, 4), (78, true, 20), (79, true, 14), (80, true, 28), (82, true, 4), (83, true, 10), (85, true, 8), (86, true, 8), (87, true, 22), (89, true, 58), (90, true, 8), (91, true, 8), (92, true, 22), (94, true, 8), (95, true, 22), (96, true, 1), (97, true, 6), (100, true, 168), (101, true, 110), (103, true, 4), (104, true, 4), (105, false, 22), (106, false, 106), (111, true, 344), (112, false, 58), (113, false, 62), (114, false, 62), (115, false, 164), (117, true, 234)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse43_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf87 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], some (1 : Int), none⟩, ⟨[(788, (1 : Int))], some (1 : Int), none⟩, ⟨[(836, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(780, (1 : Int))], some (1 : Int), none⟩, ⟨[(788, (1 : Int))], some (1 : Int), none⟩, ⟨[(836, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse43)
    (cert := [(1, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (6, true, 1), (7, true, 1), (9, true, 1), (10, true, 1), (12, true, 1), (13, true, 1), (15, true, 1), (16, true, 26), (17, true, 23), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (28, true, 1), (34, true, 1), (35, true, 1), (40, true, 85), (41, true, 2), (42, true, 8), (43, true, 1), (44, true, 49), (47, true, 2), (48, true, 2), (50, true, 2), (56, true, 2), (57, true, 1), (58, true, 1), (60, true, 1), (61, true, 1), (62, true, 1), (63, true, 1), (65, true, 26), (67, true, 26), (71, true, 2), (74, true, 4), (78, true, 4), (79, true, 2), (81, true, 4), (84, true, 2), (88, true, 2), (89, true, 25), (93, true, 2), (95, true, 2), (98, true, 1), (99, true, 1), (100, true, 3), (102, true, 9), (103, true, 50), (104, true, 1), (105, false, 2), (108, false, 8), (109, true, 85), (111, true, 52), (112, false, 25), (115, false, 2), (116, true, 1), (121, false, 49)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse43_subset r hr


end ProofLab.Erdos1011N41
