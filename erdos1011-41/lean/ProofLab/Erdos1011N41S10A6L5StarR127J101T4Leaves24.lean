import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse24

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf48 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse24)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (14, true, 2), (16, true, 2), (18, true, 2), (19, true, 2), (22, true, 2), (23, true, 2), (26, true, 2), (28, true, 2), (30, true, 2), (32, true, 2), (35, true, 4), (36, true, 38), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 40), (45, true, 2), (46, true, 18), (47, true, 2), (48, true, 2), (51, true, 2), (52, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 4), (64, true, 2), (65, true, 2), (67, true, 2), (68, true, 2), (69, true, 16), (70, true, 2), (72, true, 2), (73, true, 2), (74, true, 4), (75, true, 4), (76, true, 2), (77, true, 4), (78, true, 2), (79, true, 4), (80, true, 2), (82, true, 2), (84, true, 2), (85, true, 4), (87, true, 2), (88, true, 2), (89, true, 4), (90, true, 2), (91, true, 4), (92, true, 1), (94, true, 2), (95, true, 40), (96, true, 2), (97, true, 2), (98, true, 2), (99, false, 4), (100, false, 38), (104, false, 2), (105, true, 20), (106, false, 16), (108, true, 46)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse24_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf49 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse24)
    (cert := [(0, true, 24), (1, true, 24), (2, true, 24), (3, true, 24), (4, true, 24), (5, true, 24), (6, true, 152), (7, true, 22), (8, true, 184), (9, true, 24), (10, true, 8), (11, true, 24), (12, true, 24), (13, true, 344), (14, true, 24), (15, true, 6), (17, true, 4), (18, true, 2), (19, true, 24), (20, true, 8), (21, true, 24), (22, true, 8), (23, true, 24), (24, true, 8), (25, true, 6), (27, true, 6), (29, true, 6), (31, true, 6), (33, true, 20), (34, true, 18), (37, true, 160), (42, true, 160), (43, true, 774), (44, true, 400), (47, true, 6), (48, true, 24), (49, true, 8), (50, true, 32), (53, true, 32), (54, true, 24), (55, true, 16), (56, true, 24), (57, true, 152), (58, true, 24), (59, true, 6), (60, true, 6), (61, true, 6), (62, true, 6), (63, true, 38), (64, true, 32), (66, true, 32), (67, true, 32), (68, true, 6), (69, true, 350), (70, true, 6), (71, true, 6), (73, true, 6), (74, true, 38), (75, true, 64), (76, true, 6), (77, true, 64), (78, true, 32), (79, true, 64), (81, true, 32), (83, true, 6), (84, true, 6), (85, true, 38), (86, true, 6), (88, true, 6), (89, true, 38), (90, true, 6), (91, true, 38), (92, true, 3), (93, true, 13), (95, true, 24), (96, true, 424), (97, true, 24), (98, true, 24), (99, false, 38), (102, false, 400), (103, true, 774), (104, false, 24), (106, false, 350), (107, true, 240), (108, false, 160), (109, false, 160)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse24_subset r hr


end ProofLab.Erdos1011N41
