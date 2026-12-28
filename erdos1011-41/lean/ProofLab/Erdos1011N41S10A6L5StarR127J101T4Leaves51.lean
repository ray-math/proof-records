import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse51

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf102 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse51)
    (cert := [(0, true, 16), (1, true, 16), (2, true, 16), (3, true, 16), (4, true, 16), (6, true, 16), (7, true, 16), (8, true, 16), (9, true, 10), (10, true, 6), (11, true, 4), (12, true, 8), (13, true, 8), (14, true, 8), (15, true, 10), (17, true, 6), (18, true, 4), (19, true, 10), (21, true, 10), (22, true, 16), (23, true, 8), (24, true, 2), (25, true, 50), (26, true, 16), (27, true, 16), (28, true, 66), (29, true, 204), (31, true, 10), (33, true, 8), (34, true, 8), (35, true, 8), (36, true, 10), (38, true, 10), (41, true, 10), (42, true, 10), (43, true, 26), (45, true, 8), (46, true, 8), (47, true, 8), (48, true, 16), (49, true, 10), (51, true, 16), (52, true, 220), (53, true, 16), (54, true, 10), (57, true, 10), (58, true, 10), (59, true, 26), (61, true, 8), (62, true, 16), (63, true, 10), (65, true, 8), (66, true, 16), (67, true, 8), (68, true, 16), (70, true, 10), (71, true, 10), (72, true, 26), (76, true, 10), (77, true, 10), (78, true, 26), (80, true, 6), (81, true, 4), (82, true, 26), (83, true, 5), (84, true, 3), (85, true, 16), (86, true, 220), (87, true, 66), (88, true, 16), (89, false, 26), (90, false, 50), (95, true, 252), (97, true, 98), (99, true, 16), (100, false, 204)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse51_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf103 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse51)
    (cert := [(0, true, 24), (2, true, 24), (3, true, 24), (4, true, 24), (5, true, 24), (6, true, 24), (7, true, 24), (8, true, 24), (9, true, 10), (11, true, 10), (12, true, 12), (13, true, 12), (14, true, 12), (16, true, 10), (18, true, 10), (19, true, 8), (20, true, 2), (21, true, 10), (22, true, 24), (23, true, 4), (24, true, 6), (25, true, 270), (26, true, 24), (27, true, 24), (28, true, 294), (30, true, 24), (32, true, 10), (33, true, 12), (34, true, 12), (35, true, 12), (37, true, 10), (39, true, 10), (40, true, 10), (42, true, 10), (44, true, 34), (45, true, 12), (46, true, 12), (47, true, 12), (48, true, 24), (50, true, 10), (51, true, 24), (52, true, 24), (53, true, 24), (55, true, 10), (56, true, 10), (58, true, 10), (60, true, 34), (61, true, 12), (62, true, 24), (64, true, 10), (65, true, 12), (66, true, 24), (67, true, 12), (68, true, 24), (69, true, 10), (71, true, 10), (73, true, 34), (74, true, 6), (75, true, 4), (77, true, 10), (79, true, 34), (80, true, 2), (81, true, 8), (82, true, 34), (83, true, 5), (84, true, 7), (85, true, 24), (86, true, 24), (87, true, 294), (88, true, 24), (89, false, 34), (90, false, 270), (95, true, 72), (97, true, 342), (99, true, 24), (100, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse51_subset r hr


end ProofLab.Erdos1011N41
