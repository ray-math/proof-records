import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse12)
    (cert := [(0, true, 35), (1, true, 35), (2, true, 35), (3, true, 35), (6, true, 35), (8, true, 35), (9, true, 315), (10, true, 35), (13, true, 35), (14, true, 35), (16, true, 5), (17, true, 15), (20, true, 20), (22, true, 63), (23, true, 7), (24, true, 35), (25, true, 35), (27, true, 35), (28, true, 35), (29, true, 5), (31, true, 15), (32, true, 20), (35, true, 20), (36, true, 20), (38, true, 30), (39, true, 15), (40, true, 30), (41, true, 15), (43, true, 1310), (44, true, 395), (45, true, 280), (46, true, 280), (47, true, 320), (51, true, 20), (52, true, 63), (53, true, 7), (55, true, 70), (57, true, 70), (59, true, 20), (60, true, 20), (62, true, 20), (64, true, 20), (65, true, 90), (66, true, 56), (67, true, 14), (68, true, 70), (69, true, 70), (70, true, 20), (71, true, 20), (73, true, 15), (75, true, 5), (76, true, 20), (77, true, 90), (78, true, 28), (79, true, 56), (80, true, 63), (81, true, 49), (82, true, 20), (83, true, 140), (85, true, 35), (86, true, 35), (88, true, 140), (89, true, 35), (90, true, 35), (92, true, 20), (93, true, 20), (95, true, 90), (97, true, 20), (99, true, 20), (100, true, 90), (102, true, 20), (104, true, 90), (105, true, 10), (106, true, 25), (108, true, 35), (109, true, 430), (110, true, 355), (112, false, 90), (115, false, 395), (116, true, 1310), (118, false, 280), (119, false, 280), (120, false, 320)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse12_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse12)
    (cert := [(0, true, 16), (2, true, 16), (3, true, 16), (4, true, 16), (5, true, 16), (6, true, 16), (7, true, 112), (8, true, 16), (9, true, 144), (10, true, 16), (11, true, 16), (12, true, 12), (15, true, 16), (17, true, 22), (18, true, 12), (19, true, 10), (21, true, 16), (22, true, 16), (25, true, 16), (26, true, 16), (27, true, 16), (28, true, 16), (30, true, 22), (33, true, 16), (34, true, 6), (35, true, 22), (37, true, 22), (42, true, 54), (44, true, 586), (45, true, 128), (46, true, 128), (48, true, 224), (49, true, 858), (50, true, 22), (54, true, 32), (56, true, 32), (57, true, 32), (58, true, 208), (59, true, 22), (60, true, 22), (61, true, 22), (63, true, 22), (65, true, 54), (66, true, 16), (67, true, 16), (68, true, 32), (69, true, 32), (70, true, 22), (71, true, 22), (72, true, 4), (73, true, 14), (74, true, 4), (76, true, 22), (77, true, 54), (80, true, 64), (82, true, 22), (84, true, 64), (87, true, 32), (88, true, 64), (89, true, 16), (90, true, 16), (91, true, 22), (93, true, 22), (94, true, 54), (96, true, 16), (97, true, 2), (98, true, 4), (99, true, 22), (100, true, 54), (101, true, 22), (103, true, 54), (105, true, 11), (106, true, 5), (107, true, 16), (109, true, 602), (110, true, 16), (111, true, 16), (112, false, 54), (115, false, 586), (117, false, 16), (118, false, 128), (119, false, 128), (120, true, 1082), (121, false, 208)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse12_subset r hr


end ProofLab.Erdos1011N41
