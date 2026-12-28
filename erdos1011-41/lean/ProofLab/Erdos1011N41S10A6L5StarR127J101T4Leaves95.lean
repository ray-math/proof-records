import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse95

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf190 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse95)
    (cert := [(0, true, 18), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (12, true, 1), (13, true, 1), (14, true, 1), (16, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (24, true, 4), (25, true, 56), (26, true, 18), (27, true, 16), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 1), (34, true, 38), (38, true, 1), (39, true, 1), (40, true, 2), (41, true, 40), (43, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (50, true, 4), (51, true, 1), (52, true, 1), (53, true, 1), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 4), (59, true, 1), (60, true, 1), (61, true, 1), (63, true, 2), (64, true, 1), (65, true, 2), (66, true, 1), (67, true, 2), (68, true, 2), (69, true, 2), (72, true, 4), (73, true, 2), (74, true, 2), (77, true, 4), (79, true, 2), (80, true, 4), (83, true, 1), (85, true, 18), (86, true, 2), (87, true, 18), (88, true, 2), (89, false, 4), (90, true, 74), (91, false, 16), (92, true, 42), (93, true, 2), (94, true, 4), (95, true, 2), (96, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse95_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf191 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(654, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse95)
    (cert := [(0, true, 144), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 18), (8, true, 4), (10, true, 2), (11, true, 2), (12, true, 11), (13, true, 11), (14, true, 11), (15, true, 4), (17, true, 4), (19, true, 4), (21, true, 4), (22, true, 10), (23, true, 16), (26, true, 144), (27, true, 122), (28, true, 22), (29, true, 22), (30, true, 22), (31, true, 22), (32, true, 4), (33, true, 11), (35, true, 22), (36, true, 144), (37, true, 22), (38, true, 11), (39, true, 11), (40, true, 22), (42, true, 4), (44, true, 4), (46, true, 4), (48, true, 4), (49, true, 26), (51, true, 11), (52, true, 11), (53, true, 11), (54, true, 4), (55, true, 4), (56, true, 4), (57, true, 4), (58, true, 26), (59, true, 11), (60, true, 11), (61, true, 11), (62, true, 4), (64, true, 11), (65, true, 22), (66, true, 11), (67, true, 22), (68, true, 4), (70, true, 4), (71, true, 26), (73, true, 4), (75, true, 4), (76, true, 26), (78, true, 4), (81, true, 8), (82, true, 18), (83, true, 2), (84, true, 9), (85, true, 144), (86, true, 22), (87, true, 144), (88, true, 22), (89, false, 26), (90, true, 144), (91, false, 122), (92, true, 22), (93, true, 22), (94, true, 44), (95, true, 22), (96, true, 188)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse95_subset r hr


end ProofLab.Erdos1011N41
