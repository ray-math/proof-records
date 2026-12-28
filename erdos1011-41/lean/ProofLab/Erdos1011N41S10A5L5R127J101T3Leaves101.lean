import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse101

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf202 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse101)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 3), (8, true, 3), (9, true, 3), (11, true, 6), (12, true, 6), (15, true, 6), (16, true, 6), (18, true, 3), (19, true, 3), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 3), (24, true, 39), (27, true, 6), (30, true, 6), (31, true, 3), (32, true, 3), (33, true, 6), (34, true, 6), (36, true, 6), (40, true, 3), (41, true, 3), (42, true, 6), (44, true, 1), (45, true, 5), (47, true, 4), (48, true, 2), (49, true, 3), (50, true, 3), (51, true, 6), (53, true, 6), (54, true, 6), (55, true, 6), (57, true, 6), (58, true, 5), (59, true, 1), (63, true, 6), (64, true, 4), (65, true, 1), (67, true, 7), (69, true, 4), (70, true, 7), (71, true, 1), (72, true, 2), (73, true, 12), (75, true, 6), (76, true, 3), (77, true, 3), (78, true, 6), (80, true, 6), (81, true, 6), (82, true, 6), (83, true, 3), (85, true, 3), (86, true, 3), (87, true, 3), (88, true, 3), (89, false, 57), (90, true, 3), (91, true, 3), (92, false, 3), (94, false, 21), (95, true, 3), (96, false, 39)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse101_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf203 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse101)
    (cert := [(0, true, 72), (2, true, 72), (3, true, 72), (4, true, 72), (5, true, 72), (6, true, 72), (7, true, 54), (8, true, 36), (9, true, 72), (10, true, 18), (11, true, 126), (13, true, 126), (14, true, 126), (16, true, 126), (17, true, 54), (19, true, 72), (20, true, 126), (21, true, 126), (22, true, 126), (23, true, 72), (25, true, 72), (26, true, 810), (28, true, 126), (29, true, 126), (32, true, 126), (33, true, 126), (35, true, 126), (37, true, 54), (38, true, 72), (39, true, 126), (43, true, 126), (44, true, 6), (45, true, 120), (46, true, 100), (48, true, 26), (49, true, 72), (50, true, 54), (52, true, 126), (53, true, 126), (54, true, 126), (55, true, 126), (56, true, 92), (57, true, 140), (58, true, 20), (60, true, 36), (61, true, 18), (62, true, 72), (64, true, 20), (65, true, 46), (66, true, 20), (67, true, 20), (68, true, 146), (69, true, 74), (70, true, 146), (71, true, 54), (73, true, 234), (74, true, 18), (75, true, 126), (77, true, 126), (79, true, 126), (80, true, 126), (81, true, 126), (82, true, 126), (83, true, 63), (84, true, 72), (86, true, 72), (87, true, 72), (88, true, 72), (89, false, 1188), (90, true, 72), (91, true, 72), (92, false, 54), (94, false, 414), (95, true, 72), (96, true, 72), (97, false, 810)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse101_subset r hr


end ProofLab.Erdos1011N41
