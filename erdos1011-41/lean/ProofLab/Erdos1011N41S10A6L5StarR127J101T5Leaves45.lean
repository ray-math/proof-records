import ProofLab.Erdos1011N41S10A6L5StarR127J101T5Sparse45

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf90 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45)
    (cert := [(0, true, 41), (1, true, 8), (2, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (12, true, 8), (14, true, 8), (15, true, 8), (16, true, 5), (19, true, 5), (20, true, 4), (22, true, 4), (25, true, 4), (26, true, 3), (27, true, 1), (28, true, 1), (31, true, 5), (33, true, 5), (35, true, 2), (37, true, 3), (38, true, 8), (39, true, 2), (41, true, 3), (42, true, 41), (43, true, 41), (44, true, 33), (45, true, 139), (48, true, 5), (49, true, 4), (50, true, 4), (51, true, 4), (53, true, 5), (55, true, 5), (57, true, 5), (59, true, 5), (61, true, 13), (62, true, 4), (63, true, 4), (66, true, 4), (67, true, 5), (69, true, 5), (71, true, 5), (73, true, 5), (75, true, 13), (76, true, 4), (77, true, 4), (78, true, 4), (79, true, 5), (80, true, 4), (82, true, 8), (84, true, 8), (85, true, 4), (88, true, 5), (89, true, 5), (91, true, 13), (93, true, 5), (95, true, 5), (97, true, 13), (99, true, 5), (101, true, 13), (103, true, 13), (106, true, 1), (107, true, 3), (108, true, 33), (109, true, 8), (110, true, 41), (111, true, 8), (112, true, 8), (114, true, 82), (116, false, 33), (117, false, 139)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t5_leaf91 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45)
    (cert := [(0, true, 422), (2, true, 26), (3, true, 26), (4, true, 26), (5, true, 26), (6, true, 26), (8, true, 26), (9, true, 26), (10, true, 26), (11, true, 26), (13, true, 26), (17, true, 16), (18, true, 16), (21, true, 26), (23, true, 26), (24, true, 26), (29, true, 16), (30, true, 6), (31, true, 10), (32, true, 16), (34, true, 10), (36, true, 6), (38, true, 20), (40, true, 22), (42, true, 422), (43, true, 578), (44, true, 396), (46, true, 26), (47, true, 16), (49, true, 26), (50, true, 26), (51, true, 26), (52, true, 156), (53, true, 16), (54, true, 16), (56, true, 16), (58, true, 16), (60, true, 42), (62, true, 26), (64, true, 26), (65, true, 26), (67, true, 16), (68, true, 16), (70, true, 16), (72, true, 16), (74, true, 42), (78, true, 52), (79, true, 16), (81, true, 52), (83, true, 26), (86, true, 52), (87, true, 26), (88, true, 16), (89, true, 10), (90, true, 6), (91, true, 42), (92, true, 16), (94, true, 16), (96, true, 42), (98, true, 16), (100, true, 42), (102, true, 42), (104, true, 3), (105, true, 10), (108, true, 396), (110, true, 422), (111, true, 26), (112, true, 26), (113, true, 26), (114, true, 1000), (116, false, 396), (117, true, 26), (119, false, 156)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t5_sparse45_subset r hr


end ProofLab.Erdos1011N41
