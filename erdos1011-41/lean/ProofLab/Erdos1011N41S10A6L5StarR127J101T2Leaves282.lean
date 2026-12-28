import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse282

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf564 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(1092, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse282)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (7, true, 10), (8, true, 10), (10, true, 10), (16, true, 6), (18, true, 4), (20, true, 2), (22, true, 6), (25, true, 10), (28, true, 10), (30, true, 30), (31, true, 10), (34, true, 10), (35, true, 2), (36, true, 4), (38, true, 6), (40, true, 10), (43, true, 6), (46, true, 6), (48, true, 6), (52, true, 10), (53, true, 8), (54, true, 2), (55, true, 6), (57, true, 10), (58, true, 4), (59, true, 2), (61, true, 2), (63, true, 10), (64, true, 4), (65, true, 2), (67, true, 2), (69, true, 10), (71, true, 10), (73, true, 10), (74, true, 10), (75, true, 10), (76, true, 10), (77, true, 10), (78, true, 40), (79, true, 10), (80, true, 10), (82, true, 10), (85, true, 10), (87, true, 1), (88, true, 4), (90, true, 10), (91, true, 10), (92, true, 40), (93, true, 10), (94, true, 10), (96, true, 10), (97, false, 30), (98, true, 10), (99, false, 6), (102, true, 110), (103, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse282_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf565 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1092, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse282)
    (cert := [(0, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (8, true, 12), (9, true, 12), (11, true, 12), (12, true, 10), (13, true, 12), (14, true, 12), (15, true, 12), (16, true, 6), (17, true, 4), (18, true, 12), (19, true, 2), (20, true, 8), (21, true, 12), (22, true, 10), (23, true, 8), (24, true, 2), (26, true, 12), (27, true, 12), (28, true, 12), (29, true, 12), (32, true, 12), (33, true, 338), (37, true, 22), (39, true, 22), (41, true, 22), (42, true, 6), (43, true, 12), (44, true, 4), (45, true, 10), (46, true, 12), (47, true, 2), (48, true, 12), (49, true, 8), (50, true, 10), (51, true, 12), (56, true, 44), (60, true, 44), (62, true, 22), (66, true, 44), (68, true, 22), (70, true, 22), (72, true, 22), (81, true, 4), (83, true, 12), (84, true, 6), (86, true, 22), (87, true, 11), (89, true, 12), (91, true, 12), (92, true, 12), (93, true, 12), (96, true, 24), (99, false, 22), (100, true, 12), (101, true, 12), (104, false, 338)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse282_subset r hr


end ProofLab.Erdos1011N41
