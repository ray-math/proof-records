import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse209

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf418 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse209)
    (cert := [(0, true, 3), (3, true, 3), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 3), (8, true, 3), (10, true, 3), (11, true, 3), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 3), (18, true, 3), (20, true, 6), (21, true, 6), (22, true, 39), (25, true, 6), (27, true, 6), (29, true, 6), (30, true, 6), (32, true, 6), (34, true, 6), (36, true, 6), (39, true, 3), (40, true, 3), (42, true, 6), (44, true, 1), (45, true, 1), (46, true, 4), (47, true, 3), (48, true, 3), (49, true, 6), (50, true, 6), (52, true, 6), (53, true, 6), (54, true, 1), (55, true, 7), (57, true, 4), (59, true, 6), (61, true, 7), (63, true, 2), (64, true, 3), (65, true, 4), (66, true, 7), (68, true, 1), (69, true, 1), (70, true, 1), (71, true, 12), (72, true, 3), (73, true, 3), (74, true, 6), (75, true, 6), (78, true, 6), (81, true, 3), (83, true, 3), (84, true, 6), (85, true, 3), (86, true, 3), (87, true, 3), (90, true, 3), (91, true, 3), (92, true, 3), (94, true, 3), (95, false, 24), (96, true, 3), (97, false, 57), (98, false, 39)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse209_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf419 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse209)
    (cert := [(0, true, 72), (1, true, 72), (2, true, 72), (5, true, 72), (6, true, 72), (7, true, 72), (8, true, 54), (9, true, 54), (10, true, 72), (12, true, 126), (13, true, 126), (14, true, 126), (15, true, 126), (16, true, 126), (18, true, 54), (19, true, 72), (20, true, 126), (21, true, 126), (23, true, 72), (24, true, 810), (26, true, 126), (27, true, 126), (28, true, 60), (29, true, 66), (30, true, 108), (31, true, 18), (33, true, 126), (35, true, 126), (37, true, 72), (38, true, 54), (39, true, 126), (41, true, 26), (43, true, 100), (45, true, 80), (46, true, 46), (47, true, 72), (48, true, 54), (49, true, 126), (51, true, 126), (52, true, 126), (53, true, 126), (55, true, 120), (56, true, 112), (58, true, 20), (60, true, 126), (61, true, 86), (62, true, 20), (63, true, 146), (65, true, 74), (66, true, 146), (67, true, 20), (68, true, 34), (71, true, 252), (72, true, 126), (74, true, 126), (75, true, 126), (76, true, 18), (77, true, 18), (79, true, 18), (80, true, 72), (82, true, 126), (84, true, 126), (85, true, 63), (88, true, 72), (89, true, 72), (90, true, 72), (91, true, 72), (92, true, 72), (93, false, 54), (94, true, 72), (95, false, 414), (96, true, 72), (97, false, 1188), (98, true, 72), (99, false, 810)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse209_subset r hr


end ProofLab.Erdos1011N41
