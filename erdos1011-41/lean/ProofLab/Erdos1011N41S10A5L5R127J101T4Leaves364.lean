import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse364

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf728 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse364)
    (cert := [(0, true, 16), (1, true, 16), (2, true, 16), (3, true, 16), (5, true, 16), (6, true, 16), (7, true, 16), (9, true, 16), (11, true, 16), (12, true, 1), (13, true, 10), (14, true, 11), (17, true, 11), (18, true, 16), (20, true, 16), (22, true, 16), (23, true, 16), (24, true, 16), (25, true, 16), (26, true, 64), (27, true, 16), (28, true, 16), (29, true, 16), (30, true, 144), (31, true, 16), (32, true, 16), (34, true, 11), (35, true, 48), (39, true, 11), (41, true, 11), (42, true, 16), (44, true, 16), (45, true, 16), (46, true, 16), (47, true, 6), (48, true, 5), (50, true, 11), (51, true, 11), (53, true, 16), (54, true, 16), (55, true, 16), (56, true, 16), (58, true, 27), (61, true, 16), (63, true, 15), (65, true, 12), (66, true, 5), (67, true, 1), (68, true, 16), (69, true, 5), (70, true, 5), (71, true, 1), (72, true, 4), (73, true, 2), (74, true, 16), (75, true, 16), (77, true, 16), (78, true, 16), (80, true, 16), (81, true, 3), (82, true, 5), (83, true, 16), (85, true, 16), (86, true, 16), (87, true, 16), (89, true, 16), (92, true, 64), (93, false, 144), (94, true, 16), (98, true, 16), (99, false, 48), (100, true, 16), (102, true, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse364_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf729 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse364)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (13, true, 1), (15, true, 1), (16, true, 1), (19, true, 2), (20, true, 2), (21, true, 2), (23, true, 2), (24, true, 10), (25, true, 2), (26, true, 2), (30, true, 20), (31, true, 2), (32, true, 2), (33, true, 8), (34, true, 1), (36, true, 2), (37, true, 10), (38, true, 1), (40, true, 1), (42, true, 2), (43, true, 2), (45, true, 2), (46, true, 2), (47, true, 1), (49, true, 1), (52, true, 1), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 2), (57, true, 1), (59, true, 2), (60, true, 2), (62, true, 1), (64, true, 2), (68, true, 1), (69, true, 2), (74, true, 2), (75, true, 2), (76, true, 2), (79, true, 2), (80, true, 2), (82, true, 1), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 2), (87, true, 2), (89, true, 10), (92, true, 2), (93, false, 20), (94, true, 2), (97, false, 8), (98, true, 2), (99, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse364_subset r hr


end ProofLab.Erdos1011N41
