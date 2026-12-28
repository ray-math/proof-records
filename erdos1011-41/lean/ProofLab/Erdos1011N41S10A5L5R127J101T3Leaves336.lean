import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse336

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf672 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(1292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(1292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse336)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 4), (3, true, 10), (4, true, 56), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 6), (13, true, 10), (16, true, 10), (17, true, 10), (20, true, 4), (21, true, 2), (22, true, 2), (23, true, 10), (25, true, 10), (26, true, 10), (27, true, 4), (29, true, 4), (32, true, 4), (33, true, 4), (35, true, 56), (36, true, 4), (37, true, 66), (40, true, 10), (41, true, 10), (42, true, 4), (43, true, 4), (44, true, 4), (45, true, 4), (46, true, 10), (48, true, 10), (49, true, 10), (51, true, 4), (52, true, 2), (53, true, 2), (54, true, 4), (55, true, 4), (56, true, 20), (59, true, 4), (62, true, 20), (63, true, 10), (64, true, 10), (66, true, 10), (67, true, 10), (68, true, 4), (69, true, 4), (71, true, 4), (72, true, 4), (73, true, 4), (74, true, 4), (75, true, 1), (78, true, 10), (79, true, 6), (80, true, 10), (81, true, 10), (82, true, 10), (83, true, 10), (84, true, 10), (85, true, 10), (91, true, 46), (93, true, 10), (94, true, 10), (95, true, 10), (96, false, 40), (98, false, 56), (99, false, 76)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse336_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf673 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(1292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(36, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(1292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(748, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse336)
    (cert := [(0, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (13, true, 10), (14, true, 8), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 3), (19, true, 6), (20, true, 1), (21, true, 7), (23, true, 5), (24, true, 5), (26, true, 5), (27, true, 7), (28, true, 2), (29, true, 3), (30, true, 2), (31, true, 4), (32, true, 3), (34, true, 7), (35, true, 28), (36, true, 7), (38, true, 5), (39, true, 13), (41, true, 5), (42, true, 7), (43, true, 7), (44, true, 7), (45, true, 7), (46, true, 5), (47, true, 5), (50, true, 5), (51, true, 7), (52, true, 7), (54, true, 7), (55, true, 7), (57, true, 5), (58, true, 10), (59, true, 7), (60, true, 10), (61, true, 5), (65, true, 10), (66, true, 5), (68, true, 7), (69, true, 7), (70, true, 7), (72, true, 7), (73, true, 7), (76, true, 2), (77, true, 3), (78, true, 10), (79, true, 10), (82, true, 10), (83, true, 10), (84, true, 10), (85, true, 10), (87, true, 5), (88, true, 10), (89, false, 3), (90, true, 10), (91, true, 8), (93, true, 10), (94, true, 10), (95, true, 10), (96, false, 60), (98, false, 28), (100, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse336_subset r hr


end ProofLab.Erdos1011N41
