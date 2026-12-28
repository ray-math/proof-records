import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse82

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf164 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse82)
    (cert := [(0, true, 22), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 1), (20, true, 2), (21, true, 2), (22, true, 1), (26, true, 1), (28, true, 1), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (37, true, 4), (39, true, 62), (40, true, 20), (43, true, 2), (45, true, 2), (46, true, 1), (48, true, 2), (49, true, 22), (50, true, 42), (51, true, 1), (53, true, 1), (55, true, 40), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 4), (63, true, 1), (64, true, 1), (66, true, 1), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 1), (72, true, 1), (73, true, 4), (75, true, 1), (76, true, 2), (78, true, 2), (79, true, 2), (80, true, 1), (83, true, 1), (84, true, 2), (87, true, 2), (88, true, 2), (93, true, 4), (94, true, 2), (95, true, 1), (96, true, 1), (97, true, 4), (99, true, 2), (100, true, 4), (103, true, 1), (104, true, 20), (105, true, 22), (106, true, 2), (107, true, 2), (108, false, 4), (109, true, 62), (110, false, 20), (111, false, 40), (113, true, 2), (114, true, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse82_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf165 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse82)
    (cert := [(0, true, 6), (4, true, 6), (5, true, 6), (6, true, 5), (7, true, 6), (8, true, 6), (9, true, 6), (11, true, 6), (12, true, 6), (13, true, 4), (15, true, 127), (18, true, 6), (19, true, 6), (22, true, 6), (23, true, 2), (24, true, 2), (25, true, 6), (26, true, 2), (27, true, 2), (28, true, 6), (29, true, 2), (30, true, 2), (35, true, 4), (36, true, 6), (38, true, 6), (39, true, 127), (41, true, 6), (42, true, 6), (44, true, 173), (47, true, 10), (52, true, 10), (54, true, 10), (55, true, 121), (61, true, 10), (62, true, 4), (63, true, 6), (64, true, 4), (65, true, 6), (66, true, 4), (67, true, 6), (74, true, 10), (77, true, 20), (81, true, 20), (82, true, 10), (85, true, 20), (86, true, 10), (89, true, 1), (90, true, 2), (91, true, 1), (92, true, 6), (98, true, 10), (101, true, 10), (102, true, 5), (104, true, 6), (105, true, 6), (106, true, 6), (107, true, 6), (108, false, 10), (109, true, 133), (111, false, 121), (112, true, 12), (113, false, 173)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse82_subset r hr


end ProofLab.Erdos1011N41
