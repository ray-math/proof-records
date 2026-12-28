import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse31

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf62 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse31)
    (cert := [(0, true, 6), (3, true, 6), (4, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (10, true, 6), (11, true, 6), (13, true, 6), (15, true, 6), (16, true, 2), (18, true, 2), (20, true, 3), (23, true, 3), (25, true, 3), (28, true, 2), (30, true, 2), (31, true, 2), (33, true, 2), (35, true, 4), (36, true, 4), (38, true, 6), (41, true, 6), (42, true, 54), (43, true, 12), (44, true, 12), (46, true, 2), (47, true, 3), (49, true, 3), (50, true, 3), (52, true, 2), (55, true, 2), (56, true, 2), (58, true, 2), (60, true, 8), (62, true, 3), (64, true, 3), (65, true, 3), (67, true, 2), (68, true, 6), (69, true, 60), (70, true, 6), (72, true, 2), (73, true, 2), (75, true, 2), (77, true, 8), (78, true, 6), (79, true, 3), (82, true, 2), (83, true, 3), (84, true, 3), (85, true, 3), (88, true, 3), (89, true, 3), (90, true, 3), (93, true, 2), (95, true, 2), (97, true, 8), (98, true, 2), (100, true, 2), (102, true, 8), (103, true, 2), (105, true, 8), (107, true, 1), (108, true, 2), (109, true, 6), (110, true, 6), (111, true, 6), (112, true, 54), (113, true, 6), (114, true, 6), (115, false, 8), (118, false, 54), (120, false, 6), (121, true, 12), (122, true, 72), (124, false, 6), (125, true, 6), (126, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse31_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf63 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse31)
    (cert := [(0, true, 28), (1, true, 28), (2, true, 28), (3, true, 28), (4, true, 28), (5, true, 24), (6, true, 28), (8, true, 4), (9, true, 28), (10, true, 28), (11, true, 28), (12, true, 10), (13, true, 28), (14, true, 28), (15, true, 28), (17, true, 38), (18, true, 20), (19, true, 18), (21, true, 7), (22, true, 14), (23, true, 7), (24, true, 14), (25, true, 21), (26, true, 8), (27, true, 28), (28, true, 2), (29, true, 28), (30, true, 10), (32, true, 38), (33, true, 26), (34, true, 12), (37, true, 76), (39, true, 28), (40, true, 684), (42, true, 228), (43, true, 28), (45, true, 38), (48, true, 21), (49, true, 21), (50, true, 21), (51, true, 38), (53, true, 202), (54, true, 38), (57, true, 38), (58, true, 38), (59, true, 76), (61, true, 21), (63, true, 21), (65, true, 21), (66, true, 38), (68, true, 28), (69, true, 1142), (70, true, 28), (71, true, 38), (74, true, 38), (75, true, 38), (76, true, 76), (80, true, 59), (81, true, 38), (86, true, 59), (87, true, 4), (88, true, 7), (89, true, 7), (91, true, 45), (92, true, 4), (94, true, 38), (95, true, 38), (96, true, 76), (99, true, 38), (100, true, 38), (101, true, 76), (104, true, 38), (105, true, 76), (106, true, 2), (107, true, 17), (110, true, 712), (111, true, 28), (112, true, 228), (113, true, 28), (114, true, 56), (115, false, 76), (118, false, 228), (120, false, 56), (121, true, 28), (122, true, 1198), (124, true, 28), (125, false, 684), (126, false, 202)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse31_subset r hr


end ProofLab.Erdos1011N41
