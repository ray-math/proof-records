import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse35

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf70 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse35)
    (cert := [(1, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (14, true, 2), (15, true, 2), (17, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 4), (24, true, 2), (25, true, 1), (27, true, 2), (28, true, 1), (29, true, 1), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 4), (34, true, 4), (35, true, 4), (38, true, 8), (39, true, 128), (40, true, 72), (42, true, 24), (44, true, 4), (45, true, 2), (47, true, 1), (48, true, 2), (50, true, 1), (51, true, 1), (52, true, 2), (54, true, 4), (55, true, 4), (56, true, 4), (57, true, 4), (58, true, 8), (60, true, 3), (61, true, 3), (62, true, 3), (63, true, 4), (64, true, 30), (65, true, 4), (66, true, 4), (67, true, 4), (68, true, 8), (70, true, 7), (71, true, 4), (72, true, 7), (73, true, 2), (74, true, 7), (75, true, 2), (77, true, 4), (78, true, 4), (79, true, 8), (81, true, 4), (82, true, 4), (84, true, 8), (86, true, 4), (88, true, 8), (90, true, 1), (92, true, 1), (93, true, 74), (94, true, 2), (95, true, 24), (96, true, 2), (97, true, 2), (98, false, 8), (101, false, 24), (102, true, 128), (104, false, 30), (110, false, 72)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse35_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf71 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(654, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse35)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (5, true, 12), (6, true, 12), (8, true, 12), (10, true, 12), (11, true, 12), (12, true, 12), (13, true, 12), (14, true, 10), (16, true, 12), (18, true, 12), (19, true, 266), (23, true, 2), (24, true, 12), (25, true, 8), (26, true, 6), (27, true, 12), (28, true, 4), (29, true, 10), (30, true, 12), (36, true, 12), (37, true, 10), (39, true, 640), (41, true, 12), (42, true, 20), (43, true, 354), (45, true, 10), (46, true, 12), (48, true, 6), (49, true, 12), (50, true, 4), (51, true, 2), (52, true, 12), (53, true, 8), (59, true, 22), (60, true, 22), (61, true, 22), (62, true, 22), (64, true, 254), (69, true, 22), (70, true, 44), (72, true, 44), (73, true, 22), (74, true, 44), (75, true, 12), (76, true, 10), (80, true, 22), (83, true, 2), (85, true, 20), (87, true, 12), (89, true, 10), (91, true, 11), (94, true, 12), (95, true, 32), (96, true, 366), (98, false, 22), (101, false, 20), (102, true, 640), (104, false, 254), (110, true, 12), (111, false, 354)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse35_subset r hr


end ProofLab.Erdos1011N41
