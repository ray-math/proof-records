import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse335

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf670 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(1292, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(1292, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse335)
    (cert := [(0, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 22), (9, true, 22), (10, true, 12), (12, true, 8), (13, true, 4), (14, true, 11), (16, true, 11), (17, true, 11), (20, true, 12), (22, true, 12), (23, true, 10), (24, true, 2), (26, true, 4), (27, true, 8), (31, true, 22), (32, true, 22), (34, true, 12), (35, true, 11), (37, true, 11), (39, true, 11), (41, true, 12), (42, true, 12), (43, true, 12), (44, true, 12), (45, true, 11), (47, true, 11), (49, true, 11), (50, true, 12), (51, true, 2), (53, true, 10), (54, true, 12), (55, true, 12), (57, true, 11), (58, true, 22), (60, true, 12), (62, true, 22), (63, true, 11), (66, true, 22), (67, true, 11), (68, true, 12), (69, true, 12), (70, true, 12), (72, true, 10), (74, true, 2), (75, true, 12), (76, true, 1), (77, true, 10), (78, true, 22), (79, true, 22), (81, true, 22), (83, true, 22), (84, true, 22), (87, true, 22), (89, true, 22), (92, true, 22), (93, true, 22), (94, true, 22), (95, false, 98), (98, true, 22), (99, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse335_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf671 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(1292, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(1292, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse335)
    (cert := [(1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (9, true, 2), (11, true, 1), (12, true, 1), (15, true, 1), (16, true, 1), (18, true, 1), (19, true, 1), (21, true, 1), (23, true, 1), (25, true, 1), (28, true, 2), (29, true, 2), (30, true, 2), (33, true, 1), (36, true, 1), (38, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (50, true, 1), (52, true, 1), (54, true, 1), (55, true, 1), (56, true, 2), (57, true, 1), (59, true, 1), (61, true, 1), (62, true, 2), (64, true, 2), (65, true, 1), (68, true, 1), (69, true, 1), (71, true, 1), (73, true, 1), (75, true, 1), (77, true, 1), (78, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 2), (90, true, 2), (91, true, 2), (93, true, 2), (94, true, 2), (95, false, 7), (97, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse335_subset r hr


end ProofLab.Erdos1011N41
