import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse198

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf396 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1286, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1286, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse198)
    (cert := [(0, true, 6), (1, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 4), (11, true, 4), (13, true, 3), (16, true, 3), (17, true, 3), (21, true, 4), (23, true, 4), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 6), (29, true, 8), (31, true, 6), (32, true, 4), (33, true, 3), (35, true, 3), (37, true, 3), (39, true, 4), (40, true, 4), (42, true, 4), (43, true, 4), (44, true, 3), (45, true, 3), (46, true, 3), (47, true, 4), (49, true, 4), (51, true, 4), (52, true, 4), (54, true, 6), (55, true, 3), (56, true, 4), (58, true, 3), (59, true, 3), (60, true, 3), (62, true, 9), (63, true, 4), (64, true, 4), (66, true, 2), (67, true, 2), (69, true, 4), (70, true, 4), (71, true, 1), (72, true, 2), (73, true, 6), (74, true, 6), (75, true, 6), (76, true, 6), (77, true, 12), (78, true, 6), (79, true, 12), (80, false, 6), (82, true, 12), (83, true, 12), (84, true, 6), (85, true, 12), (86, true, 6), (87, true, 3), (88, true, 3), (89, true, 6), (90, false, 34), (91, true, 12), (92, false, 6), (93, false, 8), (98, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse198_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf397 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse198)
    (cert := [(2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 22), (10, true, 12), (11, true, 4), (12, true, 8), (14, true, 11), (15, true, 11), (18, true, 11), (19, true, 10), (20, true, 2), (22, true, 12), (25, true, 12), (26, true, 10), (27, true, 2), (28, true, 22), (30, true, 22), (32, true, 12), (34, true, 11), (36, true, 11), (38, true, 11), (39, true, 12), (41, true, 12), (42, true, 12), (43, true, 12), (44, true, 11), (45, true, 11), (46, true, 11), (47, true, 12), (48, true, 2), (50, true, 10), (51, true, 12), (52, true, 12), (53, true, 22), (54, true, 11), (57, true, 12), (58, true, 11), (59, true, 22), (61, true, 33), (63, true, 12), (64, true, 12), (65, true, 2), (67, true, 10), (68, true, 12), (70, true, 12), (71, true, 1), (72, true, 10), (73, true, 22), (74, true, 22), (75, true, 22), (76, true, 22), (77, true, 44), (78, true, 22), (79, true, 44), (80, false, 22), (82, true, 44), (83, true, 44), (84, true, 44), (85, true, 11), (86, true, 22), (88, true, 33), (89, true, 22), (90, false, 98), (91, true, 44), (92, false, 22), (93, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse198_subset r hr


end ProofLab.Erdos1011N41
