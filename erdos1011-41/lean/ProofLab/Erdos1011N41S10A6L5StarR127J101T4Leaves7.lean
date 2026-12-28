import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse7)
    (cert := [(0, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 4), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (18, true, 1), (19, true, 1), (21, true, 1), (22, true, 2), (24, true, 2), (26, true, 2), (28, true, 2), (29, true, 4), (32, true, 30), (33, true, 2), (34, true, 1), (37, true, 1), (39, true, 1), (40, true, 2), (41, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 4), (47, true, 1), (49, true, 1), (50, true, 1), (51, true, 2), (53, true, 2), (55, true, 2), (57, true, 2), (58, true, 4), (60, true, 3), (61, true, 2), (63, true, 1), (65, true, 2), (67, true, 1), (68, true, 2), (72, true, 2), (74, true, 2), (75, true, 4), (78, true, 2), (80, true, 2), (81, true, 4), (83, true, 2), (84, true, 4), (86, true, 1), (88, true, 2), (89, true, 2), (90, true, 2), (91, true, 2), (92, true, 2), (93, false, 4), (97, false, 30), (98, false, 2), (99, true, 2), (100, true, 2), (102, true, 2), (103, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse7_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse7)
    (cert := [(0, true, 84), (1, true, 74), (2, true, 74), (3, true, 10), (5, true, 10), (6, true, 84), (7, true, 84), (8, true, 84), (9, true, 84), (10, true, 154), (11, true, 84), (12, true, 70), (13, true, 84), (14, true, 84), (15, true, 14), (17, true, 14), (18, true, 47), (20, true, 47), (21, true, 47), (23, true, 14), (25, true, 14), (27, true, 14), (28, true, 14), (30, true, 70), (31, true, 28), (32, true, 854), (33, true, 14), (34, true, 37), (35, true, 10), (36, true, 47), (38, true, 10), (39, true, 37), (40, true, 70), (42, true, 14), (43, true, 14), (44, true, 14), (45, true, 14), (46, true, 98), (47, true, 47), (48, true, 17), (49, true, 30), (50, true, 47), (52, true, 14), (54, true, 14), (56, true, 14), (57, true, 14), (59, true, 98), (60, true, 131), (62, true, 14), (63, true, 37), (64, true, 27), (65, true, 67), (66, true, 10), (67, true, 27), (68, true, 84), (69, true, 13), (70, true, 7), (71, true, 10), (73, true, 14), (74, true, 14), (76, true, 56), (77, true, 42), (79, true, 14), (80, true, 14), (82, true, 98), (83, true, 14), (84, true, 98), (85, true, 5), (86, true, 2), (87, true, 35), (88, true, 84), (89, true, 84), (90, true, 84), (91, true, 84), (92, true, 84), (93, false, 98), (97, false, 854), (98, false, 70), (99, true, 84), (100, true, 84), (102, true, 84), (103, true, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse7_subset r hr


end ProofLab.Erdos1011N41
