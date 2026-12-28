import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse300

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf600 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse300)
    (cert := [(2, true, 4), (4, true, 4), (5, true, 4), (6, true, 30), (7, true, 19), (8, true, 4), (10, true, 4), (11, true, 10), (12, true, 14), (13, true, 4), (14, true, 2), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 2), (19, true, 1), (20, true, 4), (22, true, 3), (23, true, 3), (24, true, 4), (26, true, 14), (27, true, 4), (29, true, 4), (30, true, 2), (31, true, 4), (32, true, 14), (33, true, 14), (34, true, 52), (35, true, 124), (37, true, 15), (38, true, 86), (39, true, 15), (41, true, 4), (42, true, 4), (43, true, 15), (44, true, 52), (45, true, 14), (47, true, 7), (48, true, 7), (49, true, 1), (50, true, 6), (51, true, 52), (52, true, 14), (53, true, 14), (55, true, 14), (56, true, 14), (57, true, 2), (58, true, 4), (59, true, 1), (60, true, 4), (62, true, 3), (63, true, 7), (64, true, 14), (66, true, 14), (67, true, 14), (69, true, 14), (72, true, 21), (73, true, 14), (76, true, 21), (80, true, 21), (83, true, 14), (84, true, 14), (85, true, 14), (87, true, 14), (88, true, 14), (90, true, 7), (91, true, 4), (92, true, 4), (93, true, 4), (95, true, 4), (96, true, 4), (98, false, 52), (99, false, 124), (100, true, 86), (101, true, 8), (102, false, 52), (103, false, 15), (104, false, 15), (105, false, 52), (106, false, 15)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse300_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf601 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse300)
    (cert := [(0, true, 36), (1, true, 36), (3, true, 36), (8, true, 36), (9, true, 36), (10, true, 36), (11, true, 90), (12, true, 126), (13, true, 18), (14, true, 36), (15, true, 36), (16, true, 36), (18, true, 82), (19, true, 44), (20, true, 104), (21, true, 22), (23, true, 36), (24, true, 36), (25, true, 54), (26, true, 126), (27, true, 36), (28, true, 18), (29, true, 36), (31, true, 36), (32, true, 126), (33, true, 126), (34, true, 342), (35, true, 1224), (36, true, 558), (38, true, 504), (40, true, 36), (44, true, 216), (45, true, 126), (46, true, 104), (47, true, 22), (48, true, 126), (50, true, 126), (51, true, 468), (52, true, 126), (53, true, 126), (54, true, 126), (56, true, 126), (57, true, 22), (59, true, 104), (60, true, 22), (61, true, 104), (63, true, 126), (64, true, 126), (65, true, 126), (67, true, 126), (68, true, 126), (70, true, 104), (71, true, 6), (72, true, 142), (74, true, 126), (75, true, 60), (76, true, 192), (77, true, 68), (78, true, 104), (79, true, 90), (80, true, 252), (81, true, 36), (82, true, 90), (83, true, 126), (84, true, 126), (86, true, 126), (87, true, 126), (88, true, 126), (89, true, 63), (91, true, 36), (93, true, 36), (94, true, 36), (95, true, 36), (98, false, 342), (99, false, 1224), (100, true, 504), (102, false, 216), (105, false, 468), (106, true, 36), (107, false, 558)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse300_subset r hr


end ProofLab.Erdos1011N41
