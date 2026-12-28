import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse4)
    (cert := [(0, true, 14), (1, true, 12), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (9, true, 28), (10, true, 14), (11, true, 14), (12, true, 14), (13, true, 14), (14, true, 14), (15, true, 14), (17, true, 8), (19, true, 8), (20, true, 8), (21, true, 14), (23, true, 14), (25, true, 14), (27, true, 14), (28, true, 28), (31, true, 210), (32, true, 14), (33, true, 6), (34, true, 2), (35, true, 8), (37, true, 2), (38, true, 6), (39, true, 14), (40, true, 14), (42, true, 14), (43, true, 14), (44, true, 14), (45, true, 28), (46, true, 8), (47, true, 2), (48, true, 6), (49, true, 8), (50, true, 14), (52, true, 14), (54, true, 14), (56, true, 14), (57, true, 28), (60, true, 22), (61, true, 14), (63, true, 6), (64, true, 4), (65, true, 12), (66, true, 2), (68, true, 4), (69, true, 14), (70, true, 4), (71, true, 2), (72, true, 14), (74, true, 14), (75, true, 28), (78, true, 14), (80, true, 14), (81, true, 28), (83, true, 14), (84, true, 28), (85, true, 1), (87, true, 6), (89, true, 14), (90, true, 14), (91, true, 14), (92, true, 14), (93, true, 2), (94, false, 28), (98, false, 210), (99, false, 14), (101, true, 14), (103, true, 14), (104, false, 252)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse4)
    (cert := [(0, true, 84), (1, true, 62), (2, true, 84), (4, true, 84), (5, true, 84), (6, true, 84), (7, true, 84), (8, true, 84), (9, true, 154), (10, true, 84), (11, true, 70), (12, true, 84), (13, true, 84), (14, true, 14), (16, true, 14), (17, true, 31), (18, true, 22), (19, true, 53), (20, true, 53), (22, true, 14), (24, true, 14), (26, true, 14), (27, true, 14), (29, true, 70), (30, true, 28), (31, true, 854), (32, true, 14), (33, true, 53), (35, true, 40), (36, true, 13), (37, true, 22), (38, true, 31), (39, true, 70), (41, true, 14), (42, true, 14), (43, true, 14), (44, true, 14), (45, true, 98), (46, true, 53), (47, true, 22), (48, true, 31), (49, true, 53), (51, true, 14), (53, true, 14), (55, true, 14), (56, true, 14), (58, true, 98), (59, true, 62), (60, true, 75), (62, true, 14), (63, true, 44), (64, true, 31), (65, true, 62), (67, true, 22), (68, true, 9), (69, true, 84), (70, true, 44), (71, true, 22), (73, true, 14), (74, true, 14), (76, true, 56), (77, true, 42), (79, true, 14), (80, true, 14), (82, true, 98), (83, true, 14), (84, true, 98), (85, true, 7), (86, true, 4), (88, true, 31), (89, true, 84), (90, true, 84), (91, true, 84), (92, true, 84), (93, true, 22), (94, false, 98), (98, false, 854), (99, false, 70), (101, true, 84), (103, true, 84), (104, true, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse4_subset r hr


end ProofLab.Erdos1011N41
