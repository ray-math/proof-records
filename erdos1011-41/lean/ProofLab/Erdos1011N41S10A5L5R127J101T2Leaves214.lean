import ProofLab.Erdos1011N41S10A5L5R127J101T2Sparse214

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf428 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse214)
    (cert := [(9, true, 2), (14, true, 2), (17, true, 2), (18, true, 2), (27, true, 8), (28, true, 2), (31, true, 2), (35, true, 2), (36, true, 14), (37, true, 6), (46, true, 2), (47, true, 2), (48, true, 2), (54, true, 10), (55, true, 4), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 4), (64, true, 2), (75, true, 1), (84, true, 8), (85, true, 14), (86, false, 10), (87, false, 2), (88, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse214_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t2_leaf429 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t2_sparse214)
    (cert := [(0, true, 228), (1, true, 228), (2, true, 228), (3, true, 228), (4, true, 228), (5, true, 228), (6, true, 228), (7, true, 228), (8, true, 156), (9, true, 190), (10, true, 72), (11, true, 72), (12, true, 190), (13, true, 228), (15, true, 114), (16, true, 228), (17, true, 76), (18, true, 38), (19, true, 228), (20, true, 152), (21, true, 72), (22, true, 72), (23, true, 72), (24, true, 72), (25, true, 228), (26, true, 228), (29, true, 72), (30, true, 38), (31, true, 228), (32, true, 152), (33, true, 114), (34, true, 228), (35, true, 76), (38, true, 190), (39, true, 228), (40, true, 72), (41, true, 60), (42, true, 12), (43, true, 72), (44, true, 72), (45, true, 4526), (46, true, 418), (47, true, 418), (48, true, 418), (49, true, 72), (50, true, 12), (51, true, 60), (52, true, 72), (53, true, 72), (56, true, 836), (57, true, 48), (58, true, 24), (60, true, 836), (61, true, 418), (63, true, 836), (64, true, 228), (65, true, 190), (66, true, 36), (67, true, 12), (68, true, 24), (69, true, 72), (70, true, 72), (71, true, 72), (72, true, 60), (73, true, 12), (74, true, 72), (75, true, 137), (76, true, 228), (77, true, 228), (78, true, 228), (79, true, 228), (80, true, 228), (82, true, 228), (89, false, 4526)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t2_sparse214_subset r hr


end ProofLab.Erdos1011N41
