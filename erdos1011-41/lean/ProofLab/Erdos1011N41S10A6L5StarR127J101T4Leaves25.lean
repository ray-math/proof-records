import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse25

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf50 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse25)
    (cert := [(0, true, 26), (1, true, 26), (2, true, 26), (3, true, 26), (4, true, 26), (6, true, 26), (7, true, 2), (8, true, 26), (9, true, 26), (10, true, 26), (11, true, 26), (12, true, 26), (13, true, 26), (15, true, 26), (17, true, 24), (18, true, 24), (20, true, 22), (21, true, 2), (23, true, 26), (24, true, 26), (25, true, 26), (26, true, 26), (27, true, 52), (30, true, 26), (31, true, 730), (32, true, 496), (34, true, 26), (35, true, 24), (38, true, 24), (39, true, 24), (40, true, 26), (41, true, 2), (42, true, 26), (43, true, 26), (44, true, 2), (45, true, 26), (46, true, 26), (47, true, 26), (48, true, 26), (50, true, 26), (51, true, 52), (53, true, 24), (55, true, 24), (57, true, 24), (58, true, 26), (59, true, 208), (60, true, 26), (61, true, 26), (62, true, 26), (63, true, 52), (64, true, 26), (65, true, 24), (66, true, 26), (67, true, 2), (68, true, 48), (71, true, 22), (72, true, 50), (73, true, 4), (74, true, 18), (76, true, 26), (77, true, 26), (78, true, 52), (79, true, 26), (81, true, 26), (82, true, 52), (83, true, 26), (84, true, 52), (85, true, 11), (86, true, 2), (88, true, 26), (89, true, 522), (90, true, 26), (91, true, 26), (92, false, 52), (95, false, 496), (96, true, 730), (97, false, 26), (99, false, 208), (100, true, 108), (102, true, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse25_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf51 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse25)
    (cert := [(0, true, 26), (2, true, 26), (3, true, 26), (4, true, 26), (5, true, 26), (6, true, 26), (8, true, 26), (9, true, 26), (10, true, 26), (11, true, 26), (12, true, 2), (13, true, 26), (14, true, 26), (16, true, 24), (19, true, 24), (20, true, 24), (22, true, 26), (24, true, 26), (25, true, 26), (26, true, 26), (27, true, 52), (28, true, 26), (29, true, 26), (32, true, 494), (33, true, 728), (34, true, 26), (36, true, 24), (37, true, 24), (39, true, 24), (40, true, 26), (41, true, 26), (42, true, 2), (43, true, 26), (44, true, 2), (45, true, 26), (46, true, 26), (47, true, 26), (49, true, 26), (50, true, 26), (51, true, 52), (52, true, 2), (53, true, 22), (54, true, 24), (56, true, 2), (57, true, 22), (58, true, 26), (59, true, 208), (60, true, 26), (61, true, 26), (62, true, 26), (63, true, 52), (65, true, 50), (66, true, 26), (68, true, 50), (69, true, 2), (70, true, 2), (71, true, 18), (72, true, 50), (74, true, 22), (75, true, 26), (77, true, 26), (78, true, 52), (80, true, 26), (81, true, 26), (82, true, 52), (83, true, 26), (84, true, 52), (85, true, 11), (86, true, 2), (87, true, 26), (89, true, 520), (90, true, 26), (91, true, 2), (92, false, 52), (95, false, 494), (97, false, 2), (98, true, 728), (99, false, 208), (100, true, 108), (101, true, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse25_subset r hr


end ProofLab.Erdos1011N41
