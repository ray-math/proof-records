import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse343

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf686 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse343)
    (cert := [(0, true, 14), (4, true, 14), (7, true, 14), (8, true, 14), (9, true, 14), (10, true, 14), (13, true, 14), (14, true, 14), (18, true, 4), (19, true, 4), (20, true, 7), (22, true, 7), (25, true, 7), (28, true, 4), (29, true, 4), (30, true, 4), (31, true, 4), (32, true, 14), (33, true, 14), (34, true, 4), (35, true, 7), (37, true, 7), (39, true, 7), (41, true, 4), (42, true, 4), (43, true, 2), (44, true, 2), (45, true, 4), (46, true, 7), (50, true, 7), (54, true, 7), (55, true, 4), (56, true, 4), (57, true, 2), (58, true, 2), (59, true, 4), (60, true, 7), (61, true, 14), (63, true, 2), (64, true, 2), (65, true, 14), (66, true, 7), (69, true, 14), (70, true, 7), (72, true, 4), (73, true, 4), (74, true, 4), (75, true, 4), (76, true, 4), (78, true, 4), (79, true, 3), (80, true, 14), (81, true, 14), (82, true, 14), (84, true, 14), (85, true, 14), (88, true, 14), (90, true, 14), (93, true, 14), (94, true, 14), (95, true, 14), (96, true, 14), (98, true, 14), (100, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse343_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf687 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse343)
    (cert := [(0, true, 6), (1, true, 12), (2, true, 6), (3, true, 6), (5, true, 6), (6, true, 12), (8, true, 6), (9, true, 12), (10, true, 12), (11, true, 6), (12, true, 12), (13, true, 12), (14, true, 12), (15, true, 12), (16, true, 12), (17, true, 10), (20, true, 12), (21, true, 10), (22, true, 12), (23, true, 6), (24, true, 4), (25, true, 12), (26, true, 2), (27, true, 8), (36, true, 22), (38, true, 22), (40, true, 22), (46, true, 2), (47, true, 12), (48, true, 8), (49, true, 6), (50, true, 12), (51, true, 4), (52, true, 10), (53, true, 12), (62, true, 44), (67, true, 44), (68, true, 22), (69, true, 44), (71, true, 22), (77, true, 11), (81, true, 12), (82, true, 12), (83, true, 12), (84, true, 12), (85, true, 12), (90, false, 278)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse343_subset r hr


end ProofLab.Erdos1011N41
