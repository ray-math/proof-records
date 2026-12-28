import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse17

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse17)
    (cert := [(0, true, 9), (1, true, 9), (2, true, 9), (4, true, 9), (5, true, 9), (6, true, 9), (7, true, 9), (8, true, 18), (9, true, 18), (10, true, 16), (11, true, 2), (14, true, 16), (15, true, 2), (16, true, 18), (18, true, 18), (19, true, 18), (21, true, 18), (22, true, 18), (23, true, 45), (24, true, 9), (25, true, 9), (27, true, 18), (28, true, 10), (29, true, 8), (30, true, 45), (33, true, 18), (35, true, 9), (36, true, 9), (37, true, 18), (38, true, 18), (39, true, 14), (40, true, 4), (41, true, 6), (42, true, 12), (44, true, 9), (45, true, 9), (46, true, 9), (47, true, 9), (48, true, 18), (49, true, 18), (50, true, 18), (53, true, 7), (54, true, 29), (56, true, 9), (57, true, 9), (59, true, 16), (61, true, 14), (62, true, 6), (64, true, 7), (65, true, 16), (66, true, 9), (68, true, 36), (70, true, 18), (71, true, 18), (72, true, 18), (73, true, 18), (74, true, 18), (75, true, 18), (76, true, 9), (78, true, 9), (79, true, 9), (80, true, 9), (81, true, 9), (82, false, 135), (84, false, 153), (85, false, 9), (86, true, 9), (87, true, 9), (88, true, 45), (89, false, 63)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse17_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse17)
    (cert := [(1, true, 9), (2, true, 9), (3, true, 9), (4, true, 9), (5, true, 9), (6, true, 9), (7, true, 9), (8, true, 18), (9, true, 18), (11, true, 2), (12, true, 16), (13, true, 16), (14, true, 2), (17, true, 18), (18, true, 18), (19, true, 18), (20, true, 18), (22, true, 18), (24, true, 9), (25, true, 9), (26, true, 16), (27, true, 2), (28, true, 16), (29, true, 2), (31, true, 9), (32, true, 54), (33, true, 18), (34, true, 9), (36, true, 9), (37, true, 18), (38, true, 18), (40, true, 18), (42, true, 18), (43, true, 45), (46, true, 9), (47, true, 9), (48, true, 18), (49, true, 18), (50, true, 18), (51, true, 16), (52, true, 14), (55, true, 6), (57, true, 9), (58, true, 9), (60, true, 14), (62, true, 12), (63, true, 10), (64, true, 7), (65, true, 16), (67, true, 9), (69, true, 36), (70, true, 18), (71, true, 18), (72, true, 18), (73, true, 18), (74, true, 18), (75, true, 18), (76, true, 9), (77, true, 9), (79, true, 9), (80, true, 9), (81, true, 9), (82, false, 117), (84, false, 171), (85, false, 9), (86, true, 9), (87, true, 9), (89, true, 45), (90, false, 63)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse17_subset r hr


end ProofLab.Erdos1011N41
