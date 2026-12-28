import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse125

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf250 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse125)
    (cert := [(0, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (9, true, 14), (11, true, 14), (12, true, 14), (13, true, 14), (14, true, 14), (15, true, 14), (16, true, 6), (19, true, 6), (20, true, 14), (21, true, 14), (22, true, 14), (23, true, 6), (25, true, 4), (26, true, 2), (28, true, 4), (29, true, 2), (32, true, 6), (34, true, 12), (35, true, 8), (36, true, 42), (37, true, 134), (38, true, 20), (39, true, 6), (42, true, 14), (43, true, 14), (45, true, 14), (46, true, 14), (47, true, 14), (48, true, 6), (50, true, 6), (51, true, 14), (52, true, 14), (53, true, 70), (54, true, 14), (55, true, 210), (57, true, 6), (59, true, 6), (61, true, 20), (63, true, 14), (64, true, 70), (68, true, 14), (69, true, 6), (72, true, 6), (73, true, 6), (75, true, 6), (77, true, 20), (80, true, 28), (81, true, 6), (83, true, 28), (86, true, 14), (88, true, 28), (90, true, 14), (91, true, 6), (93, true, 6), (94, true, 20), (96, true, 6), (97, true, 6), (99, true, 20), (100, true, 6), (101, true, 20), (103, true, 20), (106, true, 6), (107, true, 1), (108, true, 14), (109, true, 56), (111, true, 148), (112, true, 34), (113, true, 14), (115, false, 42), (116, false, 134), (118, false, 20), (119, true, 322), (120, true, 28), (123, false, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse125_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf251 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(708, (1 : Int))], some (1 : Int), none⟩, ⟨[(812, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse125)
    (cert := [(0, true, 6), (1, true, 2), (2, true, 6), (3, true, 46), (4, true, 6), (6, true, 6), (8, true, 6), (9, true, 6), (10, true, 4), (11, true, 6), (13, true, 6), (14, true, 6), (17, true, 2), (18, true, 2), (20, true, 6), (21, true, 6), (22, true, 6), (24, true, 2), (27, true, 2), (30, true, 2), (31, true, 2), (33, true, 6), (35, true, 2), (36, true, 54), (38, true, 58), (40, true, 2), (41, true, 40), (44, true, 6), (45, true, 6), (49, true, 2), (50, true, 2), (51, true, 6), (54, true, 6), (55, true, 118), (56, true, 28), (58, true, 2), (60, true, 2), (62, true, 8), (63, true, 6), (65, true, 6), (66, true, 6), (67, true, 6), (70, true, 2), (71, true, 2), (74, true, 2), (76, true, 2), (78, true, 8), (79, true, 12), (81, true, 2), (82, true, 6), (84, true, 6), (85, true, 6), (87, true, 12), (89, true, 6), (92, true, 2), (93, true, 2), (95, true, 8), (96, true, 2), (97, true, 2), (98, true, 8), (100, true, 2), (102, true, 8), (104, true, 8), (105, true, 1), (107, true, 2), (108, true, 4), (109, true, 60), (110, true, 6), (111, true, 6), (112, true, 64), (115, false, 54), (118, false, 58), (119, true, 158), (123, true, 6), (124, false, 46)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse125_subset r hr


end ProofLab.Erdos1011N41
