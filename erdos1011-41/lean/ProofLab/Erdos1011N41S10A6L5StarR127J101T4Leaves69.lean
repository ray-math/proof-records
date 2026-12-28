import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse69

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf138 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse69)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 1), (13, true, 1), (15, true, 1), (16, true, 2), (18, true, 2), (20, true, 2), (22, true, 2), (23, true, 4), (28, true, 16), (29, true, 2), (30, true, 1), (31, true, 1), (32, true, 1), (33, true, 2), (34, true, 2), (35, true, 2), (37, true, 2), (38, true, 4), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 2), (44, true, 2), (46, true, 2), (48, true, 2), (50, true, 4), (53, true, 1), (54, true, 2), (55, true, 2), (59, true, 1), (60, true, 2), (61, true, 1), (62, true, 2), (63, true, 2), (67, true, 2), (68, true, 4), (70, true, 2), (71, true, 2), (72, true, 18), (74, true, 2), (76, true, 2), (78, true, 2), (79, true, 4), (81, true, 2), (82, true, 4), (83, true, 1), (85, true, 2), (86, true, 2), (87, true, 2), (88, true, 16), (89, true, 2), (90, true, 2), (91, false, 4), (94, false, 16), (98, true, 24), (99, true, 2), (101, true, 2), (102, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse69_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf139 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse69)
    (cert := [(0, true, 24), (2, true, 24), (4, true, 24), (5, true, 24), (6, true, 24), (7, true, 24), (8, true, 24), (9, true, 10), (11, true, 10), (12, true, 12), (14, true, 12), (15, true, 12), (17, true, 10), (19, true, 10), (21, true, 10), (22, true, 10), (24, true, 14), (25, true, 14), (26, true, 4), (27, true, 2), (28, true, 246), (29, true, 10), (30, true, 12), (31, true, 12), (32, true, 12), (33, true, 10), (34, true, 10), (35, true, 6), (36, true, 4), (37, true, 10), (38, true, 34), (39, true, 12), (40, true, 12), (41, true, 12), (43, true, 10), (45, true, 10), (47, true, 10), (49, true, 10), (51, true, 34), (52, true, 24), (53, true, 12), (56, true, 10), (57, true, 12), (58, true, 12), (59, true, 12), (61, true, 12), (62, true, 24), (64, true, 8), (65, true, 2), (66, true, 10), (69, true, 34), (70, true, 24), (71, true, 24), (72, true, 270), (73, true, 24), (74, true, 24), (75, true, 24), (77, true, 10), (78, true, 10), (80, true, 34), (81, true, 10), (82, true, 34), (83, true, 5), (84, true, 7), (85, true, 24), (86, true, 24), (87, true, 24), (88, true, 246), (89, true, 24), (91, false, 34), (94, false, 246), (98, true, 390), (99, true, 24), (101, true, 24), (102, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse69_subset r hr


end ProofLab.Erdos1011N41
