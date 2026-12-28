import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse24

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf48 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse24)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (6, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (16, true, 10), (21, true, 10), (22, true, 10), (25, true, 8), (27, true, 2), (29, true, 10), (32, true, 10), (35, true, 10), (37, true, 10), (39, true, 10), (40, true, 10), (41, true, 70), (49, true, 10), (50, true, 10), (53, true, 4), (54, true, 6), (55, true, 10), (59, true, 10), (63, true, 10), (65, true, 10), (66, true, 10), (67, true, 10), (70, true, 4), (71, true, 6), (73, true, 10), (76, true, 10), (80, true, 10), (82, true, 10), (83, true, 10), (86, true, 20), (91, true, 10), (93, true, 2), (95, true, 8), (96, true, 12), (97, true, 2), (98, true, 10), (100, true, 10), (101, true, 10), (102, true, 10), (104, true, 10), (105, true, 10), (107, true, 10), (108, true, 10), (110, true, 10), (111, true, 5), (113, true, 10), (114, true, 10), (115, true, 10), (117, true, 10), (118, true, 10), (119, false, 60), (121, false, 80), (122, true, 10), (123, true, 10), (127, true, 10), (128, false, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse24_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf49 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1420, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1420, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse24)
    (cert := [(1, true, 2), (2, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 4), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 4), (23, true, 1), (24, true, 2), (26, true, 1), (28, true, 1), (30, true, 2), (31, true, 2), (32, true, 4), (33, true, 2), (34, true, 2), (35, true, 4), (36, true, 2), (38, true, 4), (39, true, 4), (40, true, 2), (42, true, 2), (43, true, 30), (44, true, 2), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 4), (51, true, 1), (52, true, 2), (54, true, 1), (56, true, 1), (57, true, 2), (58, true, 2), (59, true, 4), (60, true, 2), (61, true, 2), (62, true, 4), (64, true, 2), (65, true, 4), (66, true, 4), (68, true, 1), (69, true, 2), (71, true, 1), (72, true, 1), (74, true, 2), (75, true, 2), (77, true, 4), (78, true, 2), (79, true, 2), (80, true, 4), (81, true, 2), (82, true, 4), (84, true, 4), (85, true, 2), (87, true, 1), (88, true, 1), (89, true, 1), (90, true, 2), (92, true, 4), (94, true, 2), (95, true, 1), (99, true, 1), (100, true, 2), (103, true, 2), (104, true, 4), (105, true, 4), (106, true, 2), (107, true, 4), (108, true, 4), (109, true, 4), (112, true, 1), (113, true, 2), (114, true, 2), (116, true, 2), (117, true, 2), (118, true, 2), (119, false, 52), (121, false, 54), (122, true, 2), (123, true, 2), (127, true, 2), (128, true, 2), (130, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse24_subset r hr


end ProofLab.Erdos1011N41
