import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse143

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf286 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1321, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1321, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse143)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 2), (4, true, 2), (5, true, 1), (6, true, 1), (7, true, 2), (8, true, 1), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (18, true, 2), (19, true, 1), (21, true, 1), (22, true, 1), (24, true, 2), (26, true, 2), (28, true, 2), (29, true, 2), (30, true, 6), (32, true, 2), (33, true, 1), (35, true, 1), (37, true, 1), (38, true, 2), (40, true, 2), (41, true, 2), (43, true, 2), (44, true, 1), (46, true, 1), (48, true, 1), (50, true, 2), (51, true, 1), (52, true, 1), (53, true, 2), (54, true, 2), (56, true, 2), (58, true, 1), (59, true, 2), (60, true, 1), (61, true, 1), (63, true, 1), (68, true, 1), (69, true, 1), (70, true, 1), (72, true, 2), (73, true, 2), (74, true, 2), (76, true, 1), (78, true, 1), (79, true, 2), (81, true, 1), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 2), (87, true, 6), (88, true, 2), (91, false, 17), (92, true, 2), (93, false, 13), (94, false, 6), (95, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse143_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf287 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1321, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(1321, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse143)
    (cert := [(0, true, 3), (2, true, 3), (3, true, 3), (7, true, 3), (9, true, 3), (10, true, 3), (12, true, 3), (16, true, 6), (17, true, 3), (18, true, 3), (19, true, 6), (20, true, 6), (22, true, 3), (23, true, 3), (24, true, 6), (25, true, 3), (27, true, 3), (28, true, 6), (29, true, 6), (30, true, 18), (31, true, 21), (32, true, 6), (34, true, 6), (36, true, 6), (37, true, 6), (39, true, 6), (40, true, 6), (42, true, 6), (43, true, 6), (44, true, 6), (45, true, 5), (47, true, 1), (49, true, 6), (50, true, 6), (51, true, 6), (53, true, 6), (54, true, 6), (55, true, 4), (56, true, 7), (57, true, 1), (59, true, 6), (60, true, 1), (61, true, 2), (62, true, 1), (63, true, 1), (64, true, 7), (65, true, 4), (66, true, 7), (67, true, 3), (70, true, 12), (71, true, 6), (72, true, 6), (73, true, 6), (74, true, 3), (75, true, 3), (76, true, 3), (77, true, 3), (79, true, 6), (80, true, 3), (82, true, 3), (84, true, 3), (85, true, 3), (86, true, 3), (88, true, 3), (89, false, 3), (91, false, 33), (92, true, 3), (93, false, 45), (94, false, 18), (96, false, 21)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse143_subset r hr


end ProofLab.Erdos1011N41
