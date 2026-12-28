import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse302

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf604 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1348, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1321, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1349, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1348, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1321, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1349, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse302)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 6), (4, true, 6), (5, true, 6), (6, true, 6), (8, true, 4), (12, true, 4), (13, true, 3), (14, true, 3), (15, true, 3), (17, true, 2), (18, true, 2), (21, true, 4), (22, true, 2), (23, true, 2), (26, true, 4), (27, true, 6), (28, true, 6), (29, true, 2), (31, true, 4), (32, true, 3), (34, true, 3), (36, true, 3), (37, true, 4), (39, true, 4), (40, true, 4), (41, true, 4), (43, true, 3), (44, true, 3), (46, true, 3), (48, true, 4), (49, true, 2), (50, true, 2), (51, true, 4), (52, true, 4), (54, true, 6), (55, true, 3), (56, true, 4), (58, true, 3), (60, true, 6), (63, true, 3), (65, true, 6), (66, true, 4), (67, true, 4), (69, true, 4), (70, true, 4), (72, true, 4), (73, true, 1), (74, true, 2), (75, true, 6), (76, true, 6), (78, true, 6), (79, true, 6), (81, true, 6), (82, true, 6), (84, true, 6), (85, true, 6), (86, true, 6), (87, true, 6), (90, true, 6), (92, true, 6), (94, false, 34), (95, false, 2), (101, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse302_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf605 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(37, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1400, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse302)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (9, true, 2), (10, true, 10), (11, true, 22), (12, true, 12), (13, true, 11), (14, true, 11), (15, true, 11), (16, true, 8), (17, true, 4), (19, true, 10), (20, true, 2), (24, true, 12), (25, true, 12), (30, true, 22), (31, true, 12), (33, true, 11), (34, true, 11), (35, true, 11), (37, true, 12), (38, true, 4), (39, true, 8), (40, true, 12), (41, true, 12), (42, true, 11), (45, true, 11), (47, true, 11), (48, true, 12), (50, true, 12), (51, true, 12), (52, true, 12), (53, true, 11), (54, true, 11), (55, true, 11), (57, true, 12), (59, true, 11), (60, true, 11), (61, true, 11), (62, true, 11), (64, true, 22), (66, true, 12), (67, true, 12), (68, true, 12), (70, true, 10), (71, true, 2), (72, true, 12), (73, true, 1), (74, true, 10), (76, true, 22), (77, true, 22), (78, true, 22), (79, true, 22), (80, true, 22), (81, true, 22), (82, true, 22), (84, true, 11), (85, true, 22), (88, true, 11), (90, true, 22), (91, true, 11), (92, true, 22), (93, true, 11), (94, false, 98), (95, true, 22), (96, false, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse302_subset r hr


end ProofLab.Erdos1011N41
