import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse370

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf740 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse370)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 6), (3, true, 14), (4, true, 8), (5, true, 14), (6, true, 14), (7, true, 14), (9, true, 14), (11, true, 11), (12, true, 11), (13, true, 3), (14, true, 8), (15, true, 14), (17, true, 14), (20, true, 14), (21, true, 14), (23, true, 56), (24, true, 14), (25, true, 126), (26, true, 14), (27, true, 14), (28, true, 14), (29, true, 14), (30, true, 14), (31, true, 42), (34, true, 11), (36, true, 11), (37, true, 11), (38, true, 14), (39, true, 14), (42, true, 14), (43, true, 14), (44, true, 11), (45, true, 11), (47, true, 11), (48, true, 14), (49, true, 14), (50, true, 14), (51, true, 14), (52, true, 3), (53, true, 3), (54, true, 6), (55, true, 10), (56, true, 3), (57, true, 14), (59, true, 3), (61, true, 22), (62, true, 3), (63, true, 5), (64, true, 3), (65, true, 14), (66, true, 8), (67, true, 8), (68, true, 14), (69, true, 14), (70, true, 14), (72, true, 14), (73, true, 14), (74, true, 4), (75, true, 3), (77, true, 14), (78, true, 14), (79, true, 14), (80, true, 14), (81, true, 14), (83, true, 56), (86, true, 14), (87, false, 126), (89, true, 28), (91, true, 28), (92, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse370_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf741 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse370)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (5, true, 22), (6, true, 22), (8, true, 14), (9, true, 6), (10, true, 8), (11, true, 11), (12, true, 11), (13, true, 11), (15, true, 8), (16, true, 6), (18, true, 12), (19, true, 2), (20, true, 14), (21, true, 12), (22, true, 2), (23, true, 22), (24, true, 22), (25, true, 118), (26, true, 22), (27, true, 22), (28, true, 22), (29, true, 22), (30, true, 14), (32, true, 22), (33, true, 22), (34, true, 11), (35, true, 11), (37, true, 11), (38, true, 14), (40, true, 10), (41, true, 4), (42, true, 14), (43, true, 14), (44, true, 11), (46, true, 11), (47, true, 11), (48, true, 14), (49, true, 14), (50, true, 14), (51, true, 14), (52, true, 11), (53, true, 11), (54, true, 11), (58, true, 14), (59, true, 22), (60, true, 11), (64, true, 11), (65, true, 22), (68, true, 14), (69, true, 14), (70, true, 10), (71, true, 4), (72, true, 14), (73, true, 14), (75, true, 3), (76, true, 8), (77, true, 22), (78, true, 22), (79, true, 22), (80, true, 22), (81, true, 22), (83, true, 22), (86, true, 22), (87, false, 118), (89, true, 44), (91, true, 44), (92, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse370_subset r hr


end ProofLab.Erdos1011N41
