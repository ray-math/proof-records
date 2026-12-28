import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse75

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf150 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse75)
    (cert := [(0, true, 16), (1, true, 16), (2, true, 16), (3, true, 16), (4, true, 16), (5, true, 16), (6, true, 16), (7, true, 16), (8, true, 16), (9, true, 16), (10, true, 4), (11, true, 6), (12, true, 10), (14, true, 8), (15, true, 8), (16, true, 8), (17, true, 6), (18, true, 4), (19, true, 4), (20, true, 6), (21, true, 10), (22, true, 10), (23, true, 8), (24, true, 6), (27, true, 12), (28, true, 220), (29, true, 50), (31, true, 236), (32, true, 66), (33, true, 10), (34, true, 8), (35, true, 8), (36, true, 8), (37, true, 16), (38, true, 8), (39, true, 16), (40, true, 8), (41, true, 16), (42, true, 10), (43, true, 10), (45, true, 10), (46, true, 10), (47, true, 26), (48, true, 8), (49, true, 8), (50, true, 8), (51, true, 10), (52, true, 10), (54, true, 10), (55, true, 10), (56, true, 26), (57, true, 8), (58, true, 8), (59, true, 8), (61, true, 10), (63, true, 16), (64, true, 8), (65, true, 8), (66, true, 16), (67, true, 10), (68, true, 10), (69, true, 26), (71, true, 10), (72, true, 10), (75, true, 26), (76, true, 10), (77, true, 26), (78, true, 5), (79, true, 3), (80, true, 50), (81, true, 236), (82, true, 16), (83, true, 16), (84, false, 26), (85, false, 220), (87, true, 302), (88, true, 64), (89, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse75_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf151 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse75)
    (cert := [(0, true, 26), (1, true, 26), (2, true, 26), (3, true, 26), (4, true, 26), (5, true, 26), (6, true, 26), (7, true, 26), (8, true, 26), (9, true, 26), (11, true, 8), (13, true, 8), (14, true, 13), (15, true, 13), (16, true, 13), (17, true, 8), (19, true, 8), (21, true, 8), (22, true, 8), (24, true, 4), (25, true, 2), (26, true, 10), (27, true, 18), (28, true, 242), (30, true, 26), (31, true, 268), (32, true, 26), (33, true, 8), (34, true, 13), (35, true, 13), (36, true, 13), (37, true, 26), (38, true, 13), (39, true, 26), (40, true, 13), (41, true, 26), (42, true, 8), (44, true, 8), (45, true, 8), (46, true, 8), (47, true, 34), (48, true, 13), (49, true, 13), (50, true, 13), (51, true, 8), (53, true, 8), (54, true, 8), (55, true, 8), (56, true, 34), (57, true, 13), (58, true, 13), (59, true, 13), (60, true, 2), (62, true, 6), (63, true, 26), (64, true, 13), (65, true, 13), (66, true, 26), (67, true, 8), (68, true, 8), (69, true, 34), (70, true, 8), (72, true, 8), (73, true, 16), (74, true, 18), (76, true, 8), (77, true, 34), (78, true, 4), (79, true, 9), (81, true, 268), (82, true, 26), (83, true, 26), (84, false, 34), (85, false, 242), (87, true, 294), (88, true, 104), (89, true, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse75_subset r hr


end ProofLab.Erdos1011N41
