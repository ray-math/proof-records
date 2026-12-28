import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse140

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf280 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse140)
    (cert := [(0, true, 18), (1, true, 12), (4, true, 18), (5, true, 18), (7, true, 6), (9, true, 18), (10, true, 18), (11, true, 18), (12, true, 18), (13, true, 12), (14, true, 6), (15, true, 12), (16, true, 12), (17, true, 16), (18, true, 2), (20, true, 18), (21, true, 18), (24, true, 12), (26, true, 6), (27, true, 6), (29, true, 12), (30, true, 12), (32, true, 114), (34, true, 18), (37, true, 12), (39, true, 18), (40, true, 18), (42, true, 18), (44, true, 12), (46, true, 12), (47, true, 12), (48, true, 12), (49, true, 18), (51, true, 18), (53, true, 2), (54, true, 16), (55, true, 12), (56, true, 12), (60, true, 12), (61, true, 12), (62, true, 4), (63, true, 20), (64, true, 6), (65, true, 2), (66, true, 4), (67, true, 6), (68, true, 6), (71, true, 36), (74, true, 18), (75, true, 2), (76, true, 20), (77, true, 14), (80, true, 2), (81, true, 20), (82, true, 12), (84, true, 12), (85, true, 12), (87, true, 12), (88, true, 12), (89, true, 3), (90, true, 6), (91, true, 18), (92, true, 6), (93, true, 18), (94, true, 18), (95, true, 18), (96, true, 18), (97, true, 18), (98, false, 6), (100, false, 66), (101, false, 66), (102, true, 18), (103, true, 18), (108, false, 114)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse140_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf281 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(742, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse140)
    (cert := [(2, true, 14), (3, true, 14), (5, true, 14), (6, true, 14), (8, true, 14), (9, true, 14), (12, true, 14), (13, true, 14), (15, true, 10), (16, true, 10), (17, true, 14), (19, true, 14), (22, true, 14), (23, true, 10), (25, true, 10), (28, true, 10), (31, true, 10), (33, true, 14), (34, true, 14), (35, true, 98), (36, true, 10), (38, true, 84), (40, true, 14), (41, true, 14), (43, true, 56), (44, true, 10), (45, true, 10), (47, true, 10), (48, true, 10), (49, true, 14), (50, true, 14), (52, true, 14), (55, true, 10), (57, true, 2), (58, true, 4), (59, true, 4), (60, true, 10), (61, true, 10), (62, true, 28), (68, true, 4), (69, true, 2), (70, true, 4), (72, true, 28), (73, true, 14), (78, true, 14), (79, true, 14), (81, true, 14), (82, true, 10), (83, true, 10), (86, true, 10), (87, true, 10), (88, true, 10), (89, true, 3), (90, true, 4), (91, true, 14), (92, true, 14), (93, true, 14), (94, true, 14), (95, true, 14), (96, true, 14), (97, true, 14), (100, false, 76), (101, false, 36), (102, true, 14), (103, true, 112), (104, true, 14), (106, true, 56), (109, false, 98)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse140_subset r hr


end ProofLab.Erdos1011N41
