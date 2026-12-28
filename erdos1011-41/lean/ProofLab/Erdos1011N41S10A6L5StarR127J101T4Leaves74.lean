import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse74

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf148 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse74)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (11, true, 5), (12, true, 5), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 3), (17, true, 2), (18, true, 5), (19, true, 5), (20, true, 3), (22, true, 2), (23, true, 3), (24, true, 3), (25, true, 3), (27, true, 4), (28, true, 85), (29, true, 66), (32, true, 93), (33, true, 74), (34, true, 8), (35, true, 8), (36, true, 5), (37, true, 4), (38, true, 4), (39, true, 4), (40, true, 5), (43, true, 5), (44, true, 5), (46, true, 5), (47, true, 13), (48, true, 4), (49, true, 4), (50, true, 4), (51, true, 5), (53, true, 5), (55, true, 5), (57, true, 5), (58, true, 13), (60, true, 8), (61, true, 4), (63, true, 5), (64, true, 4), (65, true, 4), (66, true, 4), (67, true, 4), (68, true, 4), (69, true, 4), (70, true, 5), (71, true, 5), (72, true, 13), (74, true, 5), (75, true, 5), (77, true, 13), (80, true, 5), (81, true, 13), (82, true, 1), (83, true, 3), (86, true, 74), (87, true, 93), (88, true, 8), (89, true, 8), (90, true, 8), (91, false, 13), (92, false, 85), (94, true, 167), (96, true, 16), (97, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse74_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf149 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse74)
    (cert := [(0, true, 26), (1, true, 26), (4, true, 26), (5, true, 26), (6, true, 26), (7, true, 26), (8, true, 26), (9, true, 26), (10, true, 26), (11, true, 8), (12, true, 8), (13, true, 13), (14, true, 13), (15, true, 13), (16, true, 8), (18, true, 8), (19, true, 8), (21, true, 8), (23, true, 4), (24, true, 2), (26, true, 2), (27, true, 26), (28, true, 294), (30, true, 26), (31, true, 26), (32, true, 320), (34, true, 26), (35, true, 26), (36, true, 8), (37, true, 13), (38, true, 13), (39, true, 13), (41, true, 8), (42, true, 8), (45, true, 8), (46, true, 8), (47, true, 34), (48, true, 13), (49, true, 13), (50, true, 13), (52, true, 8), (54, true, 8), (56, true, 8), (57, true, 8), (59, true, 34), (60, true, 26), (61, true, 13), (62, true, 8), (64, true, 13), (65, true, 13), (66, true, 13), (67, true, 13), (68, true, 13), (69, true, 13), (70, true, 8), (71, true, 8), (72, true, 34), (73, true, 8), (75, true, 8), (76, true, 6), (78, true, 18), (79, true, 10), (80, true, 8), (81, true, 34), (83, true, 8), (84, true, 5), (85, true, 26), (86, true, 26), (87, true, 320), (88, true, 26), (89, true, 26), (90, true, 26), (91, false, 34), (92, false, 294), (94, true, 320), (96, true, 52), (97, true, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse74_subset r hr


end ProofLab.Erdos1011N41
