import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse8)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 1), (5, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 4), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 1), (17, true, 2), (19, true, 2), (21, true, 1), (23, true, 1), (25, true, 1), (26, true, 2), (28, true, 2), (30, true, 2), (32, true, 2), (33, true, 4), (35, true, 26), (36, true, 2), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 2), (42, true, 2), (44, true, 2), (46, true, 2), (48, true, 2), (49, true, 4), (51, true, 1), (52, true, 1), (54, true, 1), (56, true, 2), (58, true, 2), (60, true, 2), (61, true, 2), (63, true, 1), (64, true, 3), (65, true, 3), (66, true, 2), (69, true, 2), (70, true, 1), (71, true, 2), (72, true, 1), (73, true, 2), (75, true, 2), (77, true, 4), (79, true, 2), (81, true, 2), (82, true, 4), (84, true, 2), (85, true, 4), (86, true, 1), (87, true, 2), (89, true, 2), (90, true, 2), (91, true, 2), (92, false, 4), (96, false, 26), (97, false, 2), (98, true, 2), (99, true, 2), (101, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse8_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(18, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse8)
    (cert := [(0, true, 2), (1, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 4), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (18, true, 2), (19, true, 2), (20, true, 1), (22, true, 1), (24, true, 1), (27, true, 2), (29, true, 2), (31, true, 2), (32, true, 2), (34, true, 4), (35, true, 30), (36, true, 2), (37, true, 1), (39, true, 1), (40, true, 1), (41, true, 2), (43, true, 2), (45, true, 2), (47, true, 2), (48, true, 2), (50, true, 4), (51, true, 1), (53, true, 1), (54, true, 1), (55, true, 2), (57, true, 2), (59, true, 2), (61, true, 2), (62, true, 4), (65, true, 3), (67, true, 2), (68, true, 1), (69, true, 2), (71, true, 1), (72, true, 2), (74, true, 2), (76, true, 2), (78, true, 4), (80, true, 2), (81, true, 2), (83, true, 4), (84, true, 2), (85, true, 4), (86, true, 1), (87, true, 2), (88, true, 2), (89, true, 2), (90, true, 2), (91, true, 2), (92, false, 4), (96, false, 30), (97, false, 2), (98, true, 2), (99, true, 2), (101, true, 2), (102, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse8_subset r hr


end ProofLab.Erdos1011N41
