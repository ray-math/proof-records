import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse239

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf478 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse239)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (6, true, 6), (7, true, 6), (8, true, 1), (9, true, 2), (10, true, 2), (11, true, 5), (12, true, 3), (15, true, 3), (16, true, 3), (19, true, 5), (20, true, 5), (23, true, 1), (24, true, 4), (25, true, 1), (26, true, 4), (29, true, 13), (31, true, 6), (32, true, 5), (33, true, 3), (34, true, 3), (36, true, 3), (37, true, 5), (38, true, 5), (39, true, 5), (41, true, 5), (43, true, 3), (45, true, 3), (46, true, 3), (47, true, 5), (48, true, 5), (49, true, 5), (50, true, 1), (51, true, 4), (52, true, 3), (53, true, 3), (54, true, 3), (55, true, 5), (56, true, 3), (57, true, 3), (58, true, 3), (59, true, 3), (60, true, 3), (61, true, 3), (62, true, 5), (64, true, 5), (65, true, 5), (66, true, 5), (67, true, 5), (69, true, 2), (70, true, 1), (72, true, 6), (73, true, 6), (74, true, 6), (75, true, 6), (76, true, 6), (78, true, 6), (81, true, 6), (83, true, 6), (84, true, 6), (85, true, 6), (86, true, 6), (87, false, 44), (90, false, 13), (91, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse239_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf479 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(9, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse239)
    (cert := [(0, true, 6), (2, true, 6), (3, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 2), (9, true, 3), (11, true, 5), (13, true, 3), (14, true, 3), (17, true, 3), (18, true, 4), (19, true, 1), (21, true, 1), (22, true, 4), (23, true, 5), (26, true, 3), (27, true, 2), (28, true, 13), (30, true, 6), (32, true, 5), (33, true, 3), (35, true, 3), (36, true, 3), (37, true, 5), (38, true, 5), (39, true, 5), (40, true, 4), (42, true, 1), (44, true, 3), (45, true, 3), (46, true, 3), (47, true, 5), (48, true, 5), (49, true, 5), (50, true, 5), (52, true, 6), (53, true, 3), (55, true, 5), (56, true, 3), (57, true, 6), (60, true, 6), (61, true, 3), (62, true, 5), (63, true, 5), (65, true, 5), (66, true, 5), (68, true, 5), (69, true, 2), (70, true, 1), (71, true, 6), (73, true, 6), (74, true, 6), (75, true, 6), (76, true, 6), (78, true, 6), (79, true, 3), (81, true, 6), (83, true, 3), (84, true, 6), (85, true, 6), (86, true, 6), (87, false, 44), (89, false, 13), (90, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse239_subset r hr


end ProofLab.Erdos1011N41
