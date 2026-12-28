import ProofLab.Erdos1011N41S10A6L5StarR127J101T2Sparse24

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf48 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse24)
    (cert := [(0, true, 14), (2, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 38), (9, true, 14), (10, true, 14), (11, true, 14), (13, true, 4), (15, true, 4), (16, true, 7), (18, true, 7), (19, true, 7), (21, true, 4), (23, true, 4), (25, true, 4), (26, true, 2), (27, true, 2), (29, true, 10), (30, true, 8), (31, true, 168), (32, true, 4), (33, true, 7), (35, true, 7), (37, true, 7), (39, true, 7), (40, true, 14), (41, true, 24), (43, true, 4), (45, true, 4), (47, true, 4), (48, true, 4), (50, true, 18), (51, true, 7), (53, true, 7), (55, true, 7), (57, true, 4), (58, true, 4), (59, true, 4), (60, true, 4), (62, true, 18), (63, true, 14), (64, true, 38), (65, true, 7), (66, true, 14), (67, true, 7), (69, true, 4), (70, true, 7), (71, true, 14), (73, true, 7), (74, true, 14), (77, true, 4), (79, true, 4), (81, true, 6), (82, true, 2), (83, true, 10), (85, true, 4), (86, true, 4), (88, true, 18), (89, true, 4), (91, true, 18), (92, true, 18), (93, true, 2), (94, true, 5), (95, true, 14), (96, true, 14), (97, true, 14), (98, true, 14), (99, true, 14), (101, false, 168), (102, true, 59), (103, false, 24), (104, true, 7), (106, true, 14), (108, true, 14), (109, true, 14), (111, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse24_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t2_leaf49 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 ++ [⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩, ⟨[(16, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t2_sparse24)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 4), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (14, true, 2), (17, true, 1), (18, true, 1), (19, true, 1), (20, true, 2), (22, true, 2), (24, true, 2), (27, true, 2), (28, true, 4), (31, true, 24), (32, true, 2), (34, true, 1), (36, true, 1), (38, true, 1), (40, true, 2), (41, true, 2), (42, true, 2), (44, true, 2), (46, true, 2), (48, true, 2), (49, true, 4), (51, true, 1), (52, true, 1), (54, true, 1), (56, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 1), (68, true, 2), (70, true, 1), (71, true, 1), (72, true, 1), (74, true, 1), (75, true, 2), (76, true, 2), (78, true, 2), (80, true, 4), (84, true, 2), (86, true, 2), (87, true, 4), (89, true, 2), (90, true, 4), (92, true, 4), (93, true, 1), (95, true, 2), (96, true, 2), (97, true, 2), (98, true, 2), (99, true, 2), (100, true, 2), (101, false, 24), (102, true, 4), (103, false, 2), (106, true, 2), (108, true, 2), (109, true, 2), (112, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t2_sparse24_subset r hr


end ProofLab.Erdos1011N41
