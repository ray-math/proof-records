import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse63

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf126 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse63)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 1), (14, true, 1), (15, true, 1), (16, true, 2), (18, true, 2), (20, true, 2), (24, true, 2), (25, true, 4), (29, true, 16), (30, true, 2), (31, true, 1), (32, true, 1), (33, true, 1), (34, true, 2), (36, true, 2), (37, true, 2), (39, true, 2), (40, true, 4), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 2), (46, true, 2), (48, true, 2), (51, true, 2), (52, true, 4), (56, true, 1), (57, true, 2), (58, true, 2), (61, true, 1), (62, true, 2), (63, true, 2), (64, true, 1), (65, true, 2), (68, true, 2), (70, true, 4), (72, true, 2), (73, true, 2), (74, true, 18), (75, true, 2), (78, true, 2), (80, true, 2), (81, true, 4), (83, true, 2), (84, true, 4), (85, true, 1), (88, true, 2), (89, true, 2), (90, true, 18), (91, true, 2), (92, true, 2), (93, false, 4), (96, false, 16), (100, true, 24), (101, true, 2), (105, true, 2), (106, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse63_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf127 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(45, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse63)
    (cert := [(0, true, 12), (1, true, 12), (3, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 5), (11, true, 5), (13, true, 6), (14, true, 6), (15, true, 6), (17, true, 5), (19, true, 5), (21, true, 4), (22, true, 1), (23, true, 5), (26, true, 2), (27, true, 12), (28, true, 3), (29, true, 123), (30, true, 5), (31, true, 6), (32, true, 6), (33, true, 6), (35, true, 5), (36, true, 5), (38, true, 5), (39, true, 5), (40, true, 17), (41, true, 6), (42, true, 6), (43, true, 6), (45, true, 5), (47, true, 5), (49, true, 4), (50, true, 1), (51, true, 5), (53, true, 17), (54, true, 6), (55, true, 6), (56, true, 6), (59, true, 5), (60, true, 12), (61, true, 6), (63, true, 12), (64, true, 6), (66, true, 3), (67, true, 2), (69, true, 5), (71, true, 17), (72, true, 12), (73, true, 12), (74, true, 135), (75, true, 12), (76, true, 12), (77, true, 12), (79, true, 5), (80, true, 5), (82, true, 17), (83, true, 5), (84, true, 17), (86, true, 5), (87, true, 1), (88, true, 12), (89, true, 12), (90, true, 135), (91, true, 12), (93, false, 17), (96, false, 123), (100, true, 195), (101, true, 12), (105, true, 12), (106, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse63_subset r hr


end ProofLab.Erdos1011N41
