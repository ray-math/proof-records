import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse86

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf172 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse86)
    (cert := [(0, true, 98), (1, true, 8), (2, true, 14), (4, true, 8), (5, true, 6), (6, true, 6), (8, true, 8), (9, true, 6), (10, true, 14), (11, true, 14), (12, true, 6), (13, true, 8), (14, true, 14), (15, true, 14), (16, true, 14), (17, true, 14), (19, true, 10), (20, true, 4), (21, true, 6), (22, true, 10), (23, true, 14), (24, true, 14), (26, true, 14), (27, true, 14), (31, true, 28), (34, true, 154), (35, true, 98), (36, true, 84), (37, true, 280), (38, true, 14), (39, true, 10), (41, true, 14), (42, true, 14), (43, true, 10), (44, true, 10), (45, true, 14), (46, true, 14), (47, true, 14), (48, true, 14), (49, true, 14), (50, true, 28), (52, true, 10), (53, true, 56), (57, true, 10), (58, true, 10), (59, true, 14), (60, true, 14), (61, true, 14), (62, true, 14), (63, true, 28), (64, true, 2), (66, true, 22), (67, true, 14), (68, true, 8), (70, true, 16), (71, true, 2), (72, true, 4), (73, true, 4), (74, true, 4), (75, true, 4), (76, true, 12), (77, true, 6), (78, true, 14), (79, true, 14), (81, true, 28), (82, true, 14), (83, true, 14), (84, true, 28), (85, true, 14), (86, true, 28), (87, true, 3), (88, true, 4), (90, true, 84), (91, true, 14), (92, true, 98), (93, true, 14), (94, true, 14), (95, true, 14), (96, false, 28), (97, true, 252), (98, false, 84), (99, true, 14), (102, false, 280), (103, true, 28), (104, false, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse86_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf173 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(872, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse86)
    (cert := [(0, true, 44), (1, true, 14), (2, true, 14), (3, true, 14), (7, true, 14), (11, true, 14), (12, true, 14), (14, true, 8), (15, true, 14), (16, true, 6), (18, true, 6), (19, true, 7), (20, true, 7), (22, true, 7), (23, true, 6), (24, true, 6), (25, true, 6), (28, true, 6), (29, true, 8), (30, true, 8), (32, true, 2), (33, true, 2), (34, true, 44), (35, true, 44), (36, true, 30), (37, true, 148), (38, true, 6), (40, true, 7), (41, true, 14), (42, true, 14), (43, true, 7), (44, true, 7), (45, true, 14), (46, true, 6), (47, true, 6), (48, true, 6), (49, true, 6), (50, true, 20), (51, true, 7), (54, true, 14), (55, true, 14), (56, true, 7), (58, true, 7), (59, true, 6), (60, true, 6), (61, true, 6), (62, true, 6), (63, true, 20), (64, true, 14), (65, true, 7), (67, true, 6), (68, true, 14), (69, true, 7), (73, true, 7), (74, true, 7), (75, true, 7), (78, true, 6), (80, true, 6), (81, true, 20), (82, true, 6), (83, true, 6), (84, true, 20), (85, true, 6), (86, true, 20), (88, true, 3), (89, true, 4), (90, true, 30), (92, true, 44), (93, true, 14), (94, true, 14), (95, true, 14), (96, false, 20), (97, true, 88), (98, false, 30), (99, true, 14), (102, false, 148), (103, true, 28), (104, true, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse86_subset r hr


end ProofLab.Erdos1011N41
