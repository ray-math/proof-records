import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse83

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf166 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse83)
    (cert := [(0, true, 9), (1, true, 1), (2, true, 1), (4, true, 1), (5, true, 1), (7, true, 1), (8, true, 1), (9, true, 3), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (16, true, 1), (18, true, 1), (19, true, 2), (21, true, 1), (22, true, 1), (27, true, 1), (28, true, 1), (30, true, 13), (31, true, 9), (32, true, 8), (33, true, 1), (34, true, 12), (35, true, 1), (38, true, 2), (39, true, 2), (40, true, 11), (45, true, 2), (51, true, 2), (53, true, 1), (54, true, 1), (55, true, 2), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 1), (64, true, 2), (67, true, 4), (70, true, 4), (74, true, 2), (77, true, 4), (78, true, 2), (81, true, 2), (85, true, 2), (88, true, 2), (90, true, 1), (92, true, 9), (93, true, 9), (94, true, 1), (95, true, 1), (96, true, 1), (97, false, 2), (98, true, 22), (99, false, 8), (101, true, 13), (102, true, 1), (103, false, 2), (104, false, 2), (106, false, 13)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse83_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf167 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(872, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse83)
    (cert := [(0, true, 12), (1, true, 2), (3, true, 2), (5, true, 2), (6, true, 1), (7, true, 2), (8, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (17, true, 1), (20, true, 1), (22, true, 1), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (29, true, 4), (30, true, 33), (31, true, 38), (32, true, 10), (33, true, 2), (35, true, 2), (36, true, 2), (37, true, 1), (39, true, 21), (41, true, 2), (42, true, 2), (43, true, 49), (44, true, 1), (46, true, 26), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (52, true, 4), (53, true, 1), (56, true, 1), (58, true, 1), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 4), (65, true, 1), (66, true, 1), (68, true, 1), (69, true, 2), (71, true, 1), (72, true, 1), (73, true, 1), (75, true, 2), (76, true, 1), (79, true, 2), (80, true, 2), (82, true, 4), (83, true, 2), (84, true, 2), (86, true, 4), (87, true, 2), (89, true, 4), (91, true, 1), (92, true, 12), (93, true, 12), (94, true, 2), (95, true, 2), (97, false, 4), (98, true, 71), (99, false, 10), (100, false, 26), (101, true, 2), (102, true, 2), (103, false, 21), (106, true, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse83_subset r hr


end ProofLab.Erdos1011N41
