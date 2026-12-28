import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse283

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf566 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse283)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 7), (5, true, 14), (6, true, 14), (7, true, 7), (8, true, 14), (9, true, 14), (10, true, 14), (11, true, 2), (12, true, 2), (14, true, 7), (15, true, 7), (16, true, 7), (17, true, 2), (18, true, 2), (20, true, 2), (21, true, 2), (22, true, 16), (23, true, 14), (24, true, 114), (25, true, 38), (26, true, 14), (27, true, 14), (28, true, 12), (29, true, 2), (30, true, 14), (31, true, 138), (32, true, 7), (33, true, 100), (34, true, 7), (35, true, 7), (36, true, 24), (39, true, 2), (40, true, 2), (41, true, 2), (43, true, 2), (44, true, 16), (45, true, 7), (46, true, 7), (47, true, 7), (48, true, 2), (50, true, 2), (52, true, 2), (54, true, 2), (55, true, 6), (56, true, 10), (58, true, 14), (59, true, 7), (60, true, 2), (61, true, 14), (62, true, 7), (63, true, 7), (64, true, 14), (66, true, 2), (67, true, 2), (68, true, 16), (69, true, 2), (70, true, 2), (71, true, 16), (72, true, 2), (75, true, 16), (77, true, 16), (78, true, 1), (79, true, 6), (80, true, 14), (81, true, 14), (82, true, 14), (83, true, 14), (85, true, 28), (86, true, 166), (87, true, 12), (89, true, 152), (90, false, 100), (91, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse283_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf567 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse283)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 20), (3, true, 20), (4, true, 10), (5, true, 20), (6, true, 20), (7, true, 10), (8, true, 20), (10, true, 18), (11, true, 2), (13, true, 2), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 2), (18, true, 2), (19, true, 2), (21, true, 2), (22, true, 22), (23, true, 20), (24, true, 150), (25, true, 20), (26, true, 20), (27, true, 20), (28, true, 18), (29, true, 2), (30, true, 20), (32, true, 10), (33, true, 130), (34, true, 10), (35, true, 10), (37, true, 20), (38, true, 150), (39, true, 2), (40, true, 2), (42, true, 2), (43, true, 2), (44, true, 22), (45, true, 10), (46, true, 10), (47, true, 10), (49, true, 2), (51, true, 2), (53, true, 2), (54, true, 2), (56, true, 18), (57, true, 4), (58, true, 20), (59, true, 10), (60, true, 2), (61, true, 20), (62, true, 10), (63, true, 10), (64, true, 20), (65, true, 2), (67, true, 2), (68, true, 22), (69, true, 2), (70, true, 2), (71, true, 22), (73, true, 2), (74, true, 14), (76, true, 8), (77, true, 22), (78, true, 1), (79, true, 9), (80, true, 20), (81, true, 20), (82, true, 20), (83, true, 20), (85, true, 40), (86, true, 190), (87, true, 18), (89, true, 20), (90, false, 130), (91, true, 170)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse283_subset r hr


end ProofLab.Erdos1011N41
