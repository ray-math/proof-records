import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse390

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf780 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse390)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 5), (10, true, 5), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 5), (16, true, 5), (18, true, 5), (21, true, 4), (22, true, 1), (23, true, 45), (24, true, 36), (25, true, 5), (26, true, 39), (29, true, 3), (30, true, 30), (31, true, 3), (32, true, 3), (33, true, 6), (34, true, 6), (35, true, 75), (36, true, 5), (38, true, 5), (40, true, 5), (42, true, 5), (43, true, 3), (44, true, 3), (45, true, 3), (46, true, 5), (48, true, 5), (49, true, 1), (50, true, 1), (51, true, 2), (52, true, 1), (53, true, 1), (54, true, 4), (55, true, 6), (56, true, 3), (57, true, 5), (59, true, 3), (60, true, 3), (61, true, 3), (62, true, 3), (63, true, 6), (64, true, 5), (66, true, 5), (67, true, 5), (70, true, 5), (71, true, 5), (73, true, 2), (74, true, 1), (75, true, 6), (76, true, 6), (77, true, 6), (78, true, 6), (80, true, 45), (82, true, 87), (83, true, 36), (86, false, 30), (87, false, 39)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse390_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf781 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse390)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 22), (9, true, 12), (10, true, 12), (11, true, 11), (12, true, 11), (13, true, 11), (15, true, 12), (17, true, 12), (19, true, 4), (20, true, 8), (21, true, 12), (24, true, 164), (25, true, 12), (27, true, 22), (28, true, 22), (29, true, 11), (30, true, 142), (31, true, 11), (32, true, 11), (33, true, 22), (34, true, 22), (35, true, 164), (37, true, 12), (39, true, 12), (41, true, 12), (42, true, 12), (43, true, 11), (44, true, 11), (45, true, 11), (46, true, 10), (47, true, 2), (48, true, 12), (50, true, 8), (52, true, 4), (53, true, 10), (54, true, 2), (55, true, 22), (56, true, 11), (58, true, 12), (59, true, 11), (60, true, 11), (61, true, 11), (62, true, 11), (63, true, 22), (65, true, 12), (66, true, 12), (68, true, 6), (69, true, 6), (70, true, 12), (72, true, 12), (73, true, 1), (74, true, 10), (75, true, 22), (76, true, 22), (77, true, 22), (78, true, 22), (82, true, 208), (83, true, 164), (86, false, 142), (87, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse390_subset r hr


end ProofLab.Erdos1011N41
