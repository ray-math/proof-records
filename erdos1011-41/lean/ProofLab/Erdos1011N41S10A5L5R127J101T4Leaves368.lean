import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse368

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf736 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse368)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 6), (4, true, 8), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 14), (10, true, 14), (12, true, 10), (13, true, 10), (14, true, 4), (15, true, 6), (16, true, 14), (18, true, 14), (21, true, 14), (22, true, 14), (24, true, 56), (25, true, 14), (26, true, 140), (27, true, 14), (28, true, 14), (29, true, 6), (30, true, 14), (31, true, 14), (32, true, 14), (33, true, 42), (36, true, 10), (38, true, 10), (39, true, 10), (40, true, 14), (41, true, 14), (44, true, 14), (45, true, 14), (47, true, 10), (48, true, 10), (50, true, 10), (51, true, 14), (52, true, 14), (53, true, 14), (54, true, 14), (55, true, 4), (56, true, 4), (58, true, 8), (59, true, 4), (60, true, 4), (61, true, 14), (63, true, 4), (65, true, 20), (66, true, 4), (67, true, 2), (69, true, 4), (70, true, 20), (72, true, 6), (73, true, 14), (74, true, 14), (75, true, 14), (77, true, 14), (78, true, 14), (79, true, 3), (80, true, 4), (82, true, 14), (83, true, 8), (84, true, 14), (85, true, 14), (86, true, 14), (87, true, 14), (89, true, 56), (92, true, 14), (93, false, 140), (96, true, 28), (97, true, 34), (98, false, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse368_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf737 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse368)
    (cert := [(0, true, 22), (1, true, 22), (3, true, 22), (4, true, 22), (6, true, 22), (7, true, 22), (9, true, 14), (10, true, 6), (11, true, 8), (12, true, 11), (13, true, 11), (15, true, 11), (16, true, 8), (17, true, 6), (19, true, 12), (20, true, 2), (21, true, 14), (22, true, 12), (23, true, 2), (24, true, 22), (25, true, 22), (26, true, 118), (27, true, 22), (28, true, 22), (30, true, 22), (31, true, 22), (32, true, 14), (34, true, 22), (35, true, 22), (36, true, 11), (37, true, 11), (39, true, 11), (40, true, 14), (42, true, 10), (43, true, 4), (44, true, 14), (45, true, 14), (46, true, 11), (49, true, 11), (50, true, 11), (51, true, 14), (52, true, 14), (53, true, 14), (54, true, 14), (55, true, 11), (57, true, 22), (62, true, 14), (63, true, 22), (64, true, 11), (68, true, 11), (69, true, 11), (71, true, 11), (73, true, 14), (74, true, 14), (75, true, 10), (76, true, 4), (77, true, 14), (78, true, 14), (80, true, 3), (81, true, 8), (82, true, 22), (83, true, 22), (85, true, 22), (86, true, 22), (87, true, 22), (89, true, 22), (92, true, 22), (93, false, 118), (96, true, 44), (97, true, 44), (98, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse368_subset r hr


end ProofLab.Erdos1011N41
