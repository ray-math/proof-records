import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (3, true, 4), (4, true, 4), (5, true, 2), (9, true, 4), (13, true, 4), (14, true, 4), (15, true, 2), (16, true, 12), (17, true, 4), (18, true, 4), (19, true, 4), (21, true, 6), (23, true, 4), (24, true, 2), (26, true, 3), (27, true, 3), (28, true, 3), (29, true, 6), (31, true, 6), (33, true, 6), (35, true, 4), (36, true, 2), (37, true, 12), (39, true, 78), (40, true, 6), (41, true, 2), (42, true, 1), (43, true, 1), (44, true, 2), (45, true, 3), (47, true, 8), (48, true, 6), (50, true, 6), (52, true, 6), (54, true, 6), (55, true, 12), (57, true, 3), (59, true, 3), (60, true, 3), (62, true, 4), (63, true, 2), (65, true, 6), (67, true, 6), (68, true, 6), (70, true, 12), (71, true, 1), (72, true, 4), (73, true, 4), (74, true, 6), (76, true, 4), (77, true, 1), (78, true, 4), (80, true, 1), (81, true, 1), (82, true, 1), (83, true, 2), (84, true, 4), (85, true, 6), (87, true, 2), (88, true, 4), (89, true, 12), (91, true, 6), (93, true, 6), (94, true, 12), (96, true, 6), (97, true, 12), (98, true, 3), (101, true, 4), (102, true, 4), (103, true, 4), (104, true, 4), (105, false, 12), (109, false, 78), (110, false, 8), (113, false, 106)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse0)
    (cert := [(0, true, 2), (2, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (16, true, 4), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (22, true, 2), (23, true, 2), (25, true, 1), (27, true, 1), (28, true, 1), (30, true, 2), (32, true, 2), (34, true, 2), (36, true, 2), (38, true, 4), (39, true, 30), (40, true, 2), (41, true, 1), (43, true, 1), (46, true, 1), (47, true, 2), (49, true, 2), (51, true, 2), (53, true, 2), (54, true, 2), (56, true, 4), (58, true, 1), (59, true, 1), (60, true, 1), (61, true, 2), (64, true, 2), (66, true, 2), (68, true, 2), (69, true, 4), (73, true, 3), (75, true, 2), (77, true, 1), (78, true, 1), (79, true, 1), (80, true, 2), (81, true, 1), (86, true, 2), (87, true, 2), (90, true, 4), (92, true, 2), (93, true, 2), (95, true, 4), (96, true, 2), (97, true, 4), (98, true, 1), (99, true, 2), (100, true, 2), (102, true, 2), (103, true, 2), (105, false, 4), (109, false, 30), (110, false, 2), (113, true, 2), (114, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse0_subset r hr


end ProofLab.Erdos1011N41
