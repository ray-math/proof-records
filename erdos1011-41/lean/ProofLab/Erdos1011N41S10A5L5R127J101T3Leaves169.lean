import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse169

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf338 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse169)
    (cert := [(1, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (8, true, 2), (12, true, 2), (13, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (23, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (30, true, 2), (31, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 6), (37, true, 2), (39, true, 2), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (45, true, 4), (48, true, 2), (51, true, 2), (53, true, 2), (54, true, 2), (55, true, 2), (58, true, 2), (61, true, 2), (63, true, 2), (64, true, 2), (66, true, 2), (67, true, 4), (71, true, 2), (72, true, 2), (74, true, 2), (75, true, 2), (78, true, 2), (80, true, 2), (81, true, 1), (84, true, 2), (85, true, 2), (87, true, 2), (88, true, 2), (89, true, 2), (92, true, 2), (93, false, 10), (94, false, 14), (95, true, 2), (97, true, 6), (98, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse169_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf339 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse169)
    (cert := [(0, true, 126), (2, true, 126), (4, true, 126), (5, true, 126), (7, true, 126), (8, true, 126), (9, true, 36), (10, true, 90), (11, true, 126), (13, true, 126), (14, true, 126), (15, true, 54), (16, true, 18), (18, true, 72), (19, true, 126), (20, true, 90), (21, true, 36), (22, true, 14), (24, true, 112), (25, true, 72), (26, true, 72), (27, true, 72), (28, true, 72), (29, true, 882), (30, true, 126), (31, true, 72), (32, true, 126), (34, true, 126), (35, true, 126), (37, true, 72), (38, true, 72), (40, true, 72), (41, true, 72), (42, true, 126), (44, true, 126), (46, true, 126), (47, true, 72), (49, true, 36), (50, true, 36), (52, true, 72), (54, true, 72), (55, true, 14), (56, true, 14), (57, true, 140), (58, true, 28), (59, true, 42), (60, true, 14), (61, true, 72), (62, true, 252), (65, true, 126), (67, true, 14), (68, true, 140), (69, true, 98), (70, true, 14), (71, true, 140), (73, true, 72), (74, true, 72), (76, true, 18), (77, true, 54), (79, true, 72), (80, true, 72), (81, true, 9), (82, true, 54), (83, true, 126), (85, true, 126), (86, true, 126), (87, true, 126), (88, true, 126), (89, true, 126), (90, false, 126), (92, true, 126), (93, false, 378), (94, false, 504), (95, true, 126), (99, false, 882)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse169_subset r hr


end ProofLab.Erdos1011N41
