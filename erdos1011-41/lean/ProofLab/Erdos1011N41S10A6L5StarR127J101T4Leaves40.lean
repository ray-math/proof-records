import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse40

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf80 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse40)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (11, true, 8), (12, true, 8), (14, true, 16), (15, true, 2), (16, true, 8), (17, true, 1), (18, true, 7), (19, true, 4), (20, true, 8), (21, true, 3), (22, true, 8), (24, true, 8), (25, true, 16), (26, true, 16), (27, true, 16), (28, true, 32), (29, true, 8), (30, true, 8), (31, true, 8), (32, true, 496), (33, true, 136), (36, true, 240), (37, true, 16), (39, true, 6), (40, true, 5), (41, true, 8), (42, true, 3), (43, true, 3), (44, true, 8), (45, true, 16), (46, true, 16), (49, true, 16), (50, true, 16), (51, true, 32), (53, true, 11), (54, true, 1), (55, true, 10), (56, true, 11), (57, true, 16), (58, true, 112), (59, true, 16), (60, true, 16), (62, true, 16), (63, true, 32), (65, true, 27), (66, true, 16), (68, true, 27), (69, true, 6), (70, true, 5), (71, true, 22), (72, true, 6), (75, true, 16), (76, true, 16), (77, true, 32), (78, true, 16), (80, true, 16), (81, true, 32), (82, true, 16), (83, true, 32), (84, true, 3), (86, true, 5), (87, true, 8), (88, true, 136), (89, true, 8), (90, true, 248), (91, true, 8), (92, false, 32), (95, false, 240), (96, true, 496), (98, false, 112), (99, true, 24), (101, false, 136)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse40_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf81 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse40)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (9, true, 12), (10, true, 12), (12, true, 10), (13, true, 8), (14, true, 2), (15, true, 12), (19, true, 12), (20, true, 12), (22, true, 4), (23, true, 2), (24, true, 4), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 22), (29, true, 12), (30, true, 12), (31, true, 12), (34, true, 12), (35, true, 306), (36, true, 210), (38, true, 10), (40, true, 12), (41, true, 12), (44, true, 12), (45, true, 10), (47, true, 10), (48, true, 10), (50, true, 10), (51, true, 22), (52, true, 12), (54, true, 12), (56, true, 12), (57, true, 10), (58, true, 84), (59, true, 10), (61, true, 10), (62, true, 10), (64, true, 22), (65, true, 24), (67, true, 10), (68, true, 24), (69, true, 12), (70, true, 12), (71, true, 12), (72, true, 12), (73, true, 2), (74, true, 8), (76, true, 10), (77, true, 22), (79, true, 10), (80, true, 10), (81, true, 22), (82, true, 10), (83, true, 22), (84, true, 5), (85, true, 1), (87, true, 12), (89, true, 12), (90, true, 222), (91, true, 12), (92, false, 22), (95, false, 210), (98, false, 84), (99, true, 36), (101, true, 318)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse40_subset r hr


end ProofLab.Erdos1011N41
