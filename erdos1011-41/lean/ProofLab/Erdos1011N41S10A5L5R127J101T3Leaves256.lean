import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse256

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf512 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse256)
    (cert := [(0, true, 126), (4, true, 126), (5, true, 126), (6, true, 126), (7, true, 126), (8, true, 126), (9, true, 126), (10, true, 36), (11, true, 162), (12, true, 162), (13, true, 162), (15, true, 162), (17, true, 36), (18, true, 126), (19, true, 162), (20, true, 54), (22, true, 108), (24, true, 162), (26, true, 162), (27, true, 684), (29, true, 36), (30, true, 126), (33, true, 162), (35, true, 162), (36, true, 162), (37, true, 162), (39, true, 36), (41, true, 126), (42, true, 162), (43, true, 162), (44, true, 162), (46, true, 22), (47, true, 22), (48, true, 118), (50, true, 162), (51, true, 162), (52, true, 36), (53, true, 126), (55, true, 162), (56, true, 162), (57, true, 22), (58, true, 184), (60, true, 118), (62, true, 90), (63, true, 54), (64, true, 18), (66, true, 184), (67, true, 66), (68, true, 8), (69, true, 66), (70, true, 58), (71, true, 184), (72, true, 22), (73, true, 14), (75, true, 324), (77, true, 162), (78, true, 162), (80, true, 162), (82, true, 72), (84, true, 90), (86, true, 126), (87, true, 36), (89, true, 162), (90, true, 81), (91, true, 126), (92, true, 126), (95, true, 126), (97, true, 126), (98, true, 126), (100, true, 90), (101, false, 1332), (102, false, 684), (103, false, 684)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse256_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf513 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse256)
    (cert := [(1, true, 14), (2, true, 14), (3, true, 14), (7, true, 14), (8, true, 14), (9, true, 14), (10, true, 4), (11, true, 18), (12, true, 18), (13, true, 14), (14, true, 4), (15, true, 14), (16, true, 4), (18, true, 18), (19, true, 18), (21, true, 12), (23, true, 6), (25, true, 18), (26, true, 18), (28, true, 54), (30, true, 14), (31, true, 4), (32, true, 4), (33, true, 14), (34, true, 4), (35, true, 14), (36, true, 18), (37, true, 18), (38, true, 14), (40, true, 4), (42, true, 18), (43, true, 18), (45, true, 18), (48, true, 18), (49, true, 58), (51, true, 18), (52, true, 2), (53, true, 14), (54, true, 2), (55, true, 18), (56, true, 18), (58, true, 10), (59, true, 6), (61, true, 20), (63, true, 14), (65, true, 4), (66, true, 10), (67, true, 10), (69, true, 16), (71, true, 14), (72, true, 4), (74, true, 36), (76, true, 18), (79, true, 18), (81, true, 18), (83, true, 8), (84, true, 10), (85, true, 14), (86, true, 4), (88, true, 18), (90, true, 9), (93, true, 14), (94, true, 14), (95, true, 14), (96, true, 14), (97, true, 14), (98, true, 14), (100, true, 14), (101, false, 112), (102, false, 112), (103, true, 54), (104, false, 76)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse256_subset r hr


end ProofLab.Erdos1011N41
