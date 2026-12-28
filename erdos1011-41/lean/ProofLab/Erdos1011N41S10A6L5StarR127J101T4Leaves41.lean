import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse41

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf82 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse41)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 16), (14, true, 4), (15, true, 7), (16, true, 2), (17, true, 8), (18, true, 1), (19, true, 3), (20, true, 8), (22, true, 16), (23, true, 16), (24, true, 16), (26, true, 8), (27, true, 8), (28, true, 8), (29, true, 24), (31, true, 8), (32, true, 8), (33, true, 48), (34, true, 456), (35, true, 88), (38, true, 288), (39, true, 16), (40, true, 8), (41, true, 3), (42, true, 6), (43, true, 5), (44, true, 5), (45, true, 6), (46, true, 16), (47, true, 16), (49, true, 16), (50, true, 16), (51, true, 32), (52, true, 11), (53, true, 11), (54, true, 2), (55, true, 9), (56, true, 40), (57, true, 16), (58, true, 72), (59, true, 16), (61, true, 16), (63, true, 16), (64, true, 32), (65, true, 4), (67, true, 23), (68, true, 16), (70, true, 27), (71, true, 6), (72, true, 27), (73, true, 6), (76, true, 16), (77, true, 16), (78, true, 32), (80, true, 16), (82, true, 16), (83, true, 32), (84, true, 16), (85, true, 32), (86, true, 3), (88, true, 5), (89, true, 8), (90, true, 88), (91, true, 8), (92, true, 296), (93, true, 8), (94, false, 32), (97, false, 288), (98, true, 456), (100, false, 72), (101, true, 64), (103, false, 40), (104, false, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse41_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf83 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse41)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (9, true, 12), (10, true, 12), (12, true, 10), (13, true, 10), (15, true, 12), (17, true, 12), (20, true, 12), (21, true, 10), (23, true, 10), (24, true, 10), (25, true, 2), (26, true, 2), (27, true, 6), (30, true, 22), (31, true, 12), (32, true, 12), (33, true, 12), (36, true, 12), (37, true, 306), (38, true, 210), (39, true, 10), (40, true, 12), (42, true, 12), (44, true, 12), (46, true, 10), (47, true, 10), (48, true, 10), (50, true, 10), (51, true, 22), (52, true, 12), (53, true, 12), (54, true, 12), (57, true, 10), (58, true, 84), (60, true, 10), (62, true, 10), (63, true, 10), (64, true, 22), (65, true, 12), (66, true, 12), (69, true, 10), (70, true, 24), (71, true, 12), (72, true, 24), (73, true, 12), (74, true, 2), (75, true, 8), (77, true, 10), (78, true, 22), (79, true, 4), (81, true, 6), (82, true, 10), (83, true, 22), (84, true, 10), (85, true, 22), (86, true, 5), (87, true, 1), (89, true, 12), (91, true, 12), (92, true, 222), (93, true, 12), (94, false, 22), (97, false, 210), (100, false, 84), (101, true, 36), (104, true, 318)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse41_subset r hr


end ProofLab.Erdos1011N41
