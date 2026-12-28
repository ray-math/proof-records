import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse149

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf298 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse149)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 2), (15, true, 2), (16, true, 1), (18, true, 1), (19, true, 1), (20, true, 2), (22, true, 2), (24, true, 2), (25, true, 2), (27, true, 4), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 22), (36, true, 2), (39, true, 1), (41, true, 1), (42, true, 1), (44, true, 2), (46, true, 2), (48, true, 2), (49, true, 2), (51, true, 4), (53, true, 1), (54, true, 1), (55, true, 1), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 4), (63, true, 1), (64, true, 1), (65, true, 1), (67, true, 2), (68, true, 2), (69, true, 1), (71, true, 1), (72, true, 2), (73, true, 2), (74, true, 2), (76, true, 4), (78, true, 2), (79, true, 2), (81, true, 4), (83, true, 2), (84, true, 4), (85, true, 4), (87, true, 1), (89, true, 2), (90, true, 2), (91, true, 2), (93, true, 2), (96, true, 6), (98, false, 22), (99, true, 2), (100, true, 2), (101, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse149_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf299 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse149)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (9, true, 14), (10, true, 14), (11, true, 14), (12, true, 14), (14, true, 4), (15, true, 4), (16, true, 7), (17, true, 7), (19, true, 7), (21, true, 4), (23, true, 4), (24, true, 4), (26, true, 4), (28, true, 10), (29, true, 6), (30, true, 2), (31, true, 10), (32, true, 14), (33, true, 14), (34, true, 24), (35, true, 172), (37, true, 4), (38, true, 7), (40, true, 7), (42, true, 7), (43, true, 2), (45, true, 2), (47, true, 4), (48, true, 4), (50, true, 4), (52, true, 18), (53, true, 7), (54, true, 7), (55, true, 7), (56, true, 4), (58, true, 4), (59, true, 4), (60, true, 4), (61, true, 18), (62, true, 7), (64, true, 7), (65, true, 7), (66, true, 4), (68, true, 14), (70, true, 7), (71, true, 7), (72, true, 14), (73, true, 4), (75, true, 4), (77, true, 18), (78, true, 4), (80, true, 4), (82, true, 18), (83, true, 4), (84, true, 18), (86, true, 18), (87, true, 2), (88, true, 5), (89, true, 14), (90, true, 14), (91, true, 24), (92, true, 14), (93, true, 14), (94, false, 10), (96, true, 52), (98, false, 172), (99, true, 14), (100, true, 14), (101, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse149_subset r hr


end ProofLab.Erdos1011N41
