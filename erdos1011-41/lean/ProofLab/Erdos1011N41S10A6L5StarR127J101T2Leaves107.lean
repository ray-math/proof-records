import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse107

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf214 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse107)
    (cert := [(1, true, 2), (2, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (13, true, 2), (14, true, 2), (16, true, 1), (19, true, 1), (22, true, 1), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (30, true, 4), (31, true, 2), (34, true, 32), (35, true, 16), (37, true, 2), (39, true, 8), (40, true, 2), (41, true, 2), (43, true, 1), (44, true, 2), (46, true, 2), (47, true, 2), (49, true, 8), (50, true, 2), (51, true, 8), (52, true, 56), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 4), (58, true, 1), (60, true, 1), (63, true, 1), (66, true, 8), (67, true, 8), (68, true, 8), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 2), (74, true, 4), (76, true, 3), (78, true, 2), (79, true, 1), (80, true, 2), (83, true, 1), (84, true, 2), (88, true, 2), (89, true, 2), (90, true, 4), (92, true, 2), (93, true, 2), (94, true, 4), (96, true, 6), (97, true, 4), (99, true, 4), (103, true, 1), (104, true, 2), (105, true, 32), (106, true, 2), (107, true, 18), (108, true, 8), (109, true, 2), (111, false, 32), (112, false, 16), (115, false, 8), (117, true, 2), (120, true, 8), (121, true, 8), (122, true, 64), (123, true, 3), (124, true, 3), (125, true, 2), (126, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse107_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf215 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse107)
    (cert := [(0, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (7, true, 12), (8, true, 12), (9, true, 12), (10, true, 10), (11, true, 12), (12, true, 12), (15, true, 12), (16, true, 2), (17, true, 8), (18, true, 12), (19, true, 10), (20, true, 12), (21, true, 6), (22, true, 4), (27, true, 2), (28, true, 8), (29, true, 12), (31, true, 12), (32, true, 12), (33, true, 12), (36, true, 12), (38, true, 372), (42, true, 22), (45, true, 22), (48, true, 22), (57, true, 22), (58, true, 10), (59, true, 12), (60, true, 2), (61, true, 12), (62, true, 8), (63, true, 6), (64, true, 12), (65, true, 4), (73, true, 12), (75, true, 10), (77, true, 44), (81, true, 44), (82, true, 22), (85, true, 44), (86, true, 12), (87, true, 10), (91, true, 22), (95, true, 22), (98, true, 22), (100, true, 4), (101, true, 18), (102, true, 11), (105, true, 12), (106, true, 12), (108, true, 12), (109, true, 12), (114, true, 12), (117, true, 12), (119, true, 24), (122, false, 372)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse107_subset r hr


end ProofLab.Erdos1011N41
