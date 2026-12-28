import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse369

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf738 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse369)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 4), (3, true, 2), (4, true, 6), (5, true, 4), (6, true, 6), (7, true, 2), (8, true, 6), (10, true, 6), (12, true, 5), (13, true, 5), (14, true, 1), (15, true, 4), (16, true, 6), (18, true, 6), (21, true, 6), (22, true, 6), (24, true, 24), (25, true, 6), (26, true, 56), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 6), (31, true, 18), (34, true, 5), (36, true, 5), (37, true, 5), (38, true, 6), (39, true, 6), (42, true, 6), (43, true, 6), (44, true, 5), (45, true, 1), (46, true, 4), (48, true, 5), (49, true, 6), (50, true, 6), (51, true, 6), (52, true, 6), (53, true, 1), (54, true, 1), (55, true, 2), (56, true, 6), (57, true, 1), (58, true, 6), (60, true, 5), (62, true, 6), (63, true, 1), (64, true, 3), (65, true, 1), (66, true, 6), (67, true, 4), (68, true, 4), (69, true, 6), (70, true, 6), (71, true, 6), (73, true, 6), (74, true, 6), (75, true, 2), (76, true, 1), (78, true, 6), (79, true, 6), (80, true, 2), (81, true, 6), (82, true, 6), (83, true, 6), (85, true, 24), (88, true, 6), (89, false, 56), (91, true, 18), (94, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse369_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf739 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse369)
    (cert := [(0, true, 22), (1, true, 22), (3, true, 22), (4, true, 22), (6, true, 22), (7, true, 22), (9, true, 14), (10, true, 6), (11, true, 8), (12, true, 11), (13, true, 11), (14, true, 11), (16, true, 8), (17, true, 6), (19, true, 12), (20, true, 2), (21, true, 14), (22, true, 12), (23, true, 2), (24, true, 22), (25, true, 22), (26, true, 140), (27, true, 22), (28, true, 22), (29, true, 22), (30, true, 14), (32, true, 22), (33, true, 22), (34, true, 11), (35, true, 11), (37, true, 11), (38, true, 14), (40, true, 10), (41, true, 4), (42, true, 14), (43, true, 14), (44, true, 11), (47, true, 11), (48, true, 11), (49, true, 14), (50, true, 14), (51, true, 14), (52, true, 14), (53, true, 11), (54, true, 11), (55, true, 11), (59, true, 14), (60, true, 22), (61, true, 11), (65, true, 11), (66, true, 22), (69, true, 14), (70, true, 14), (71, true, 10), (72, true, 4), (73, true, 14), (74, true, 14), (76, true, 3), (77, true, 8), (78, true, 22), (79, true, 22), (80, true, 22), (81, true, 22), (82, true, 22), (83, true, 22), (85, true, 22), (88, true, 22), (89, false, 140), (91, true, 66), (94, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse369_subset r hr


end ProofLab.Erdos1011N41
