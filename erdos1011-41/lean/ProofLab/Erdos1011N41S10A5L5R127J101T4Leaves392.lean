import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse392

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf784 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse392)
    (cert := [(1, true, 2), (2, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (11, true, 2), (12, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 1), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 2), (25, true, 2), (26, true, 1), (27, true, 10), (30, true, 1), (31, true, 2), (32, true, 1), (33, true, 2), (34, true, 1), (36, true, 1), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 1), (42, true, 1), (44, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (53, true, 1), (55, true, 1), (57, true, 1), (58, true, 1), (59, true, 1), (60, true, 1), (62, true, 1), (64, true, 1), (66, true, 2), (67, true, 2), (68, true, 1), (69, true, 1), (70, true, 1), (74, true, 1), (76, true, 1), (78, true, 1), (79, true, 1), (81, true, 2), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (87, true, 2), (89, true, 6), (90, true, 1), (93, true, 2), (96, true, 2), (97, true, 2), (98, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse392_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf785 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse392)
    (cert := [(0, true, 38), (1, true, 38), (2, true, 38), (3, true, 38), (4, true, 38), (5, true, 19), (8, true, 19), (9, true, 38), (10, true, 38), (12, true, 8), (13, true, 6), (14, true, 2), (15, true, 19), (16, true, 19), (17, true, 19), (19, true, 8), (20, true, 8), (22, true, 8), (23, true, 8), (24, true, 38), (25, true, 38), (26, true, 22), (28, true, 38), (29, true, 8), (31, true, 38), (32, true, 19), (33, true, 38), (35, true, 19), (36, true, 19), (37, true, 38), (38, true, 38), (39, true, 38), (40, true, 8), (41, true, 8), (43, true, 8), (45, true, 8), (47, true, 19), (48, true, 19), (49, true, 19), (50, true, 8), (51, true, 6), (52, true, 2), (54, true, 8), (56, true, 8), (58, true, 19), (60, true, 19), (61, true, 19), (62, true, 8), (63, true, 19), (65, true, 19), (66, true, 19), (67, true, 38), (68, true, 19), (69, true, 8), (71, true, 8), (72, true, 6), (73, true, 2), (75, true, 8), (77, true, 8), (79, true, 8), (80, true, 11), (81, true, 38), (83, true, 38), (84, true, 38), (85, true, 38), (87, true, 38), (89, true, 114), (90, true, 22), (93, true, 38), (96, true, 38), (97, true, 38), (98, true, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse392_subset r hr


end ProofLab.Erdos1011N41
