import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse247

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf494 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse247)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 3), (8, true, 6), (9, true, 3), (10, true, 3), (11, true, 6), (14, true, 6), (15, true, 6), (16, true, 6), (18, true, 3), (19, true, 3), (20, true, 6), (21, true, 6), (22, true, 3), (23, true, 39), (26, true, 6), (29, true, 6), (30, true, 3), (31, true, 3), (32, true, 6), (33, true, 6), (34, true, 6), (36, true, 6), (37, true, 6), (38, true, 1), (39, true, 5), (41, true, 4), (42, true, 2), (43, true, 3), (44, true, 3), (45, true, 6), (48, true, 6), (49, true, 3), (50, true, 3), (51, true, 6), (54, true, 6), (55, true, 5), (56, true, 1), (58, true, 6), (59, true, 4), (60, true, 1), (62, true, 7), (64, true, 4), (65, true, 7), (66, true, 1), (67, true, 2), (68, true, 12), (69, true, 6), (71, true, 6), (72, true, 6), (73, true, 3), (75, true, 3), (76, true, 6), (78, true, 6), (79, true, 3), (81, true, 3), (82, true, 3), (83, true, 3), (84, true, 3), (85, true, 3), (86, true, 3), (88, false, 27), (90, false, 57), (91, true, 3), (92, false, 39)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse247_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf495 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse247)
    (cert := [(1, true, 18), (2, true, 18), (3, true, 18), (4, true, 18), (5, true, 18), (6, true, 18), (8, true, 18), (10, true, 18), (12, true, 18), (13, true, 18), (15, true, 18), (16, true, 18), (17, true, 18), (20, true, 18), (21, true, 18), (22, true, 18), (24, true, 18), (25, true, 54), (27, true, 18), (28, true, 18), (31, true, 18), (32, true, 18), (33, true, 18), (35, true, 18), (36, true, 18), (37, true, 18), (38, true, 6), (39, true, 12), (40, true, 10), (42, true, 8), (44, true, 18), (46, true, 18), (47, true, 18), (49, true, 18), (52, true, 18), (53, true, 20), (54, true, 14), (55, true, 2), (57, true, 18), (59, true, 2), (60, true, 10), (61, true, 2), (62, true, 2), (63, true, 20), (64, true, 2), (65, true, 20), (68, true, 36), (70, true, 18), (71, true, 18), (72, true, 18), (74, true, 18), (77, true, 18), (78, true, 18), (79, true, 9), (80, true, 18), (82, true, 18), (83, true, 18), (84, true, 18), (85, true, 18), (86, true, 18), (88, false, 54), (90, false, 162), (91, true, 18), (92, true, 18), (93, false, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse247_subset r hr


end ProofLab.Erdos1011N41
