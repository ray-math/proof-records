import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse56

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf112 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse56)
    (cert := [(1, true, 6), (2, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 3), (11, true, 3), (12, true, 6), (14, true, 6), (16, true, 4), (17, true, 8), (18, true, 12), (20, true, 3), (23, true, 3), (26, true, 3), (29, true, 3), (30, true, 3), (31, true, 3), (32, true, 3), (33, true, 6), (34, true, 99), (35, true, 3), (37, true, 12), (39, true, 12), (41, true, 12), (43, true, 3), (44, true, 3), (45, true, 3), (47, true, 3), (48, true, 15), (49, true, 12), (51, true, 12), (52, true, 6), (53, true, 6), (54, true, 3), (55, true, 3), (58, true, 3), (59, true, 3), (60, true, 15), (61, true, 8), (62, true, 14), (63, true, 2), (66, true, 3), (67, true, 14), (68, true, 6), (69, true, 2), (70, true, 2), (72, true, 8), (73, true, 14), (74, true, 4), (75, true, 2), (76, true, 24), (78, true, 12), (80, true, 3), (81, true, 3), (82, true, 15), (83, true, 6), (84, true, 6), (85, true, 105), (87, true, 3), (88, true, 3), (89, true, 15), (90, true, 3), (91, true, 15), (93, true, 3), (94, true, 3), (95, true, 6), (96, true, 6), (97, true, 105), (98, true, 6), (99, true, 6), (100, false, 15), (103, false, 99), (107, true, 117), (109, true, 6), (111, false, 12), (112, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse56_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf113 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1060, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse56)
    (cert := [(0, true, 72), (1, true, 72), (3, true, 72), (4, true, 72), (5, true, 72), (6, true, 72), (9, true, 42), (10, true, 18), (11, true, 24), (13, true, 72), (15, true, 56), (16, true, 16), (19, true, 72), (21, true, 6), (22, true, 36), (24, true, 30), (25, true, 12), (26, true, 30), (27, true, 12), (28, true, 42), (30, true, 72), (33, true, 42), (34, true, 918), (35, true, 42), (36, true, 72), (38, true, 24), (39, true, 8), (40, true, 40), (42, true, 72), (43, true, 42), (44, true, 42), (45, true, 12), (46, true, 30), (47, true, 42), (48, true, 114), (49, true, 72), (50, true, 72), (52, true, 72), (54, true, 42), (55, true, 42), (56, true, 24), (57, true, 18), (59, true, 42), (60, true, 114), (61, true, 8), (62, true, 8), (63, true, 8), (64, true, 80), (65, true, 40), (66, true, 42), (68, true, 64), (71, true, 80), (72, true, 8), (73, true, 80), (77, true, 144), (78, true, 72), (79, true, 42), (81, true, 42), (82, true, 114), (83, true, 72), (84, true, 72), (85, true, 990), (86, true, 42), (88, true, 42), (89, true, 114), (90, true, 42), (91, true, 114), (92, true, 21), (94, true, 15), (95, true, 72), (96, true, 72), (97, true, 990), (98, true, 72), (100, false, 114), (103, false, 918), (107, true, 1134), (109, true, 72), (111, false, 72), (112, true, 72), (113, false, 216)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse56_subset r hr


end ProofLab.Erdos1011N41
