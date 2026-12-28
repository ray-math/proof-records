import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse339

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf678 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1292, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1292, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse339)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (8, true, 22), (9, true, 22), (10, true, 22), (11, true, 4), (12, true, 8), (13, true, 12), (14, true, 11), (16, true, 11), (17, true, 11), (18, true, 10), (19, true, 2), (20, true, 12), (22, true, 12), (23, true, 12), (24, true, 98), (27, true, 22), (28, true, 12), (30, true, 11), (31, true, 11), (32, true, 11), (33, true, 12), (35, true, 12), (38, true, 12), (39, true, 2), (40, true, 10), (41, true, 11), (43, true, 11), (44, true, 11), (46, true, 12), (48, true, 12), (50, true, 12), (52, true, 12), (54, true, 11), (55, true, 11), (56, true, 11), (58, true, 12), (60, true, 11), (61, true, 11), (62, true, 11), (66, true, 11), (67, true, 22), (70, true, 12), (72, true, 2), (73, true, 10), (75, true, 12), (77, true, 12), (78, true, 10), (79, true, 2), (82, true, 1), (83, true, 10), (85, true, 22), (86, true, 22), (87, true, 22), (88, true, 22), (89, true, 22), (90, true, 22), (96, true, 22), (97, true, 22), (98, true, 22), (99, true, 22), (100, true, 22), (101, true, 22), (103, false, 98), (104, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse339_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf679 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1292, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1292, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse339)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 2), (4, true, 2), (5, true, 8), (6, true, 10), (7, true, 8), (8, true, 10), (9, true, 10), (10, true, 10), (12, true, 2), (13, true, 2), (14, true, 8), (15, true, 2), (16, true, 10), (17, true, 10), (18, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (25, true, 10), (26, true, 68), (29, true, 2), (30, true, 10), (31, true, 10), (32, true, 10), (34, true, 2), (36, true, 2), (37, true, 2), (39, true, 2), (42, true, 10), (43, true, 10), (45, true, 10), (47, true, 2), (49, true, 2), (51, true, 2), (53, true, 2), (56, true, 20), (57, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 12), (64, true, 4), (65, true, 10), (67, true, 12), (68, true, 8), (69, true, 10), (71, true, 2), (72, true, 2), (74, true, 2), (76, true, 2), (79, true, 2), (80, true, 2), (81, true, 3), (84, true, 8), (85, true, 10), (86, true, 10), (87, true, 10), (88, true, 10), (89, true, 10), (90, true, 10), (99, true, 10), (100, true, 10), (101, true, 10), (103, true, 10), (104, false, 68)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse339_subset r hr


end ProofLab.Erdos1011N41
