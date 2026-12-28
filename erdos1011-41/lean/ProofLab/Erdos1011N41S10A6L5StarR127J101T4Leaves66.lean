import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse66

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf132 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse66)
    (cert := [(0, true, 12), (1, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 6), (10, true, 6), (11, true, 24), (13, true, 4), (14, true, 20), (16, true, 24), (19, true, 6), (20, true, 6), (24, true, 6), (25, true, 6), (27, true, 6), (28, true, 6), (29, true, 12), (30, true, 6), (31, true, 198), (32, true, 6), (33, true, 4), (34, true, 20), (35, true, 16), (37, true, 8), (38, true, 24), (40, true, 6), (41, true, 6), (42, true, 6), (44, true, 6), (45, true, 30), (46, true, 24), (47, true, 24), (49, true, 12), (50, true, 12), (51, true, 6), (52, true, 6), (53, true, 6), (54, true, 6), (55, true, 30), (57, true, 28), (59, true, 20), (60, true, 6), (61, true, 8), (63, true, 4), (64, true, 28), (66, true, 8), (67, true, 16), (68, true, 28), (69, true, 4), (70, true, 8), (71, true, 48), (73, true, 12), (74, true, 12), (75, true, 6), (77, true, 6), (78, true, 30), (79, true, 12), (80, true, 12), (81, true, 210), (83, true, 6), (84, true, 6), (85, true, 30), (87, true, 6), (88, true, 30), (89, true, 3), (91, true, 9), (92, true, 12), (93, true, 12), (94, true, 198), (95, true, 12), (97, false, 30), (100, false, 198), (104, true, 234), (105, true, 12), (107, true, 12), (108, false, 96)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse66_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf133 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse66)
    (cert := [(1, true, 36), (2, true, 36), (4, true, 36), (5, true, 36), (6, true, 36), (8, true, 21), (9, true, 3), (10, true, 18), (11, true, 16), (12, true, 20), (14, true, 16), (15, true, 20), (17, true, 36), (18, true, 21), (21, true, 21), (22, true, 12), (23, true, 9), (25, true, 21), (26, true, 6), (28, true, 15), (29, true, 36), (31, true, 459), (32, true, 21), (34, true, 36), (36, true, 36), (39, true, 36), (40, true, 21), (41, true, 21), (43, true, 21), (44, true, 21), (45, true, 57), (46, true, 36), (48, true, 36), (49, true, 36), (51, true, 21), (52, true, 21), (53, true, 21), (54, true, 21), (55, true, 57), (56, true, 24), (57, true, 40), (58, true, 4), (59, true, 4), (60, true, 21), (61, true, 40), (62, true, 24), (63, true, 4), (65, true, 4), (67, true, 4), (68, true, 40), (72, true, 72), (73, true, 36), (75, true, 3), (76, true, 18), (77, true, 21), (78, true, 57), (79, true, 36), (80, true, 36), (81, true, 495), (82, true, 9), (83, true, 12), (84, true, 21), (85, true, 57), (86, true, 6), (87, true, 15), (88, true, 57), (89, true, 3), (90, true, 15), (92, true, 36), (93, true, 36), (94, true, 459), (95, true, 36), (96, true, 36), (97, false, 57), (100, false, 459), (104, true, 567), (105, true, 36), (107, true, 36), (108, true, 36), (109, false, 108)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse66_subset r hr


end ProofLab.Erdos1011N41
