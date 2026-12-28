import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse166

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf332 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1318, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1356, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1318, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1356, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse166)
    (cert := [(1, true, 2), (3, true, 2), (6, true, 2), (7, true, 2), (10, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 1), (19, true, 1), (22, true, 1), (23, true, 2), (24, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (30, true, 2), (31, true, 2), (32, true, 1), (34, true, 1), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 1), (45, true, 1), (46, true, 2), (48, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (54, true, 1), (55, true, 1), (56, true, 1), (58, true, 2), (60, true, 1), (61, true, 1), (62, true, 1), (67, true, 1), (69, true, 2), (71, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (76, true, 2), (78, true, 1), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 6), (86, true, 2), (87, false, 2), (89, true, 2), (90, false, 12), (91, false, 12), (92, false, 2), (94, true, 5), (95, true, 1), (96, true, 2), (98, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse166_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf333 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1318, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1356, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1318, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1356, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse166)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (17, true, 10), (18, true, 10), (19, true, 4), (20, true, 6), (21, true, 10), (23, true, 10), (25, true, 10), (26, true, 10), (27, true, 10), (28, true, 10), (29, true, 70), (30, true, 30), (31, true, 10), (32, true, 10), (33, true, 8), (35, true, 2), (37, true, 10), (39, true, 10), (40, true, 10), (41, true, 10), (42, true, 10), (44, true, 10), (45, true, 10), (47, true, 10), (49, true, 10), (50, true, 10), (51, true, 10), (53, true, 10), (56, true, 20), (57, true, 10), (59, true, 2), (61, true, 2), (62, true, 12), (63, true, 6), (64, true, 2), (65, true, 10), (66, true, 10), (68, true, 10), (70, true, 10), (71, true, 10), (72, true, 10), (73, true, 10), (75, true, 10), (76, true, 10), (77, true, 5), (79, true, 10), (80, true, 10), (81, true, 10), (82, true, 10), (83, true, 10), (86, true, 10), (89, true, 10), (90, false, 40), (91, false, 90), (92, false, 30), (96, true, 10), (99, false, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse166_subset r hr


end ProofLab.Erdos1011N41
