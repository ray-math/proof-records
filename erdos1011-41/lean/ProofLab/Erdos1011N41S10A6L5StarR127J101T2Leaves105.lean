import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse105

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf210 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse105)
    (cert := [(0, true, 14), (2, true, 14), (4, true, 14), (5, true, 14), (8, true, 14), (9, true, 14), (10, true, 14), (12, true, 10), (14, true, 10), (16, true, 14), (17, true, 14), (19, true, 14), (20, true, 10), (22, true, 10), (24, true, 2), (25, true, 8), (26, true, 4), (27, true, 6), (29, true, 14), (30, true, 2), (31, true, 4), (32, true, 4), (33, true, 14), (35, true, 104), (36, true, 152), (37, true, 56), (38, true, 14), (39, true, 270), (40, true, 10), (42, true, 14), (44, true, 14), (45, true, 14), (46, true, 42), (48, true, 14), (50, true, 10), (52, true, 14), (53, true, 10), (54, true, 10), (55, true, 10), (56, true, 24), (58, true, 14), (59, true, 14), (60, true, 14), (62, true, 10), (64, true, 10), (65, true, 10), (66, true, 10), (67, true, 24), (69, true, 14), (70, true, 14), (72, true, 10), (74, true, 14), (76, true, 14), (78, true, 14), (79, true, 28), (83, true, 14), (84, true, 10), (85, true, 10), (86, true, 24), (87, true, 10), (88, true, 10), (90, true, 24), (91, true, 24), (92, true, 24), (93, true, 5), (94, true, 2), (95, true, 14), (96, true, 104), (97, true, 14), (98, true, 166), (99, true, 14), (102, false, 104), (103, false, 152), (105, true, 284), (106, false, 10), (107, true, 56), (108, true, 14), (111, true, 14), (112, true, 14), (113, true, 14), (114, false, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse105_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf211 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse105)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 2), (6, true, 4), (7, true, 26), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 2), (13, true, 2), (15, true, 4), (18, true, 4), (19, true, 4), (21, true, 2), (23, true, 2), (25, true, 2), (28, true, 2), (30, true, 4), (31, true, 2), (33, true, 4), (34, true, 86), (35, true, 24), (36, true, 58), (41, true, 2), (42, true, 18), (43, true, 22), (45, true, 4), (47, true, 4), (48, true, 4), (49, true, 4), (51, true, 2), (52, true, 4), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 6), (57, true, 4), (59, true, 4), (61, true, 4), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 6), (68, true, 8), (71, true, 2), (73, true, 4), (75, true, 4), (77, true, 4), (80, true, 4), (81, true, 4), (82, true, 4), (84, true, 2), (85, true, 2), (86, true, 6), (87, true, 2), (88, true, 2), (89, true, 6), (91, true, 6), (92, true, 6), (93, true, 1), (94, true, 1), (95, true, 4), (96, true, 24), (97, true, 4), (98, true, 62), (99, true, 4), (100, true, 4), (101, true, 86), (102, false, 24), (103, false, 58), (106, false, 2), (108, true, 4), (111, true, 18), (112, true, 8), (113, true, 4), (115, false, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse105_subset r hr


end ProofLab.Erdos1011N41
