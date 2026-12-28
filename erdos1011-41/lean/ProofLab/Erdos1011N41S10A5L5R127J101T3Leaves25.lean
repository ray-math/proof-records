import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse25

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf50 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1420, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1420, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse25)
    (cert := [(0, true, 38), (1, true, 38), (2, true, 38), (3, true, 38), (4, true, 38), (5, true, 38), (6, true, 38), (7, true, 6), (8, true, 6), (9, true, 6), (11, true, 6), (12, true, 6), (13, true, 44), (14, true, 6), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 44), (20, true, 19), (21, true, 6), (23, true, 19), (24, true, 19), (25, true, 6), (26, true, 6), (27, true, 44), (28, true, 6), (29, true, 6), (30, true, 44), (31, true, 6), (32, true, 44), (33, true, 44), (34, true, 38), (35, true, 38), (37, true, 38), (39, true, 6), (41, true, 6), (42, true, 6), (44, true, 6), (46, true, 30), (47, true, 14), (48, true, 19), (49, true, 6), (51, true, 19), (52, true, 19), (53, true, 6), (54, true, 6), (55, true, 44), (57, true, 6), (58, true, 6), (60, true, 6), (62, true, 38), (63, true, 6), (64, true, 44), (65, true, 44), (66, true, 19), (67, true, 6), (69, true, 19), (70, true, 19), (71, true, 4), (72, true, 2), (73, true, 6), (75, true, 28), (76, true, 16), (78, true, 6), (79, true, 6), (80, true, 44), (81, true, 6), (82, true, 44), (83, true, 44), (84, true, 6), (85, true, 19), (86, true, 19), (87, true, 19), (88, true, 6), (90, true, 8), (91, true, 32), (92, true, 4), (94, true, 38), (95, true, 19), (96, true, 19), (97, true, 38), (98, true, 6), (99, true, 44), (100, true, 44), (101, true, 6), (102, true, 44), (103, true, 44), (104, true, 44), (106, true, 6), (107, true, 13), (108, true, 38), (109, true, 38), (110, true, 32), (111, true, 38), (112, true, 38), (113, true, 38), (114, false, 412), (116, false, 450), (117, true, 38), (118, true, 38), (122, true, 38), (123, true, 38), (125, true, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse25_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf51 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse25)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 4), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 4), (20, true, 1), (22, true, 2), (23, true, 1), (24, true, 1), (25, true, 2), (26, true, 2), (27, true, 4), (28, true, 2), (29, true, 2), (30, true, 4), (31, true, 2), (32, true, 4), (33, true, 4), (34, true, 2), (35, true, 2), (36, true, 30), (38, true, 2), (40, true, 2), (42, true, 2), (43, true, 2), (45, true, 4), (48, true, 1), (50, true, 2), (51, true, 1), (52, true, 1), (53, true, 2), (54, true, 2), (55, true, 4), (56, true, 2), (59, true, 2), (61, true, 4), (63, true, 2), (64, true, 4), (65, true, 4), (66, true, 1), (68, true, 2), (69, true, 1), (70, true, 1), (72, true, 2), (74, true, 2), (77, true, 4), (78, true, 2), (79, true, 2), (80, true, 4), (81, true, 2), (82, true, 4), (83, true, 4), (84, true, 2), (85, true, 1), (86, true, 1), (87, true, 1), (89, true, 2), (93, true, 4), (94, true, 2), (95, true, 1), (96, true, 1), (97, true, 2), (98, true, 2), (99, true, 4), (100, true, 4), (101, true, 2), (102, true, 4), (103, true, 4), (104, true, 4), (105, true, 1), (108, true, 2), (109, true, 2), (111, true, 2), (112, true, 2), (113, true, 2), (114, false, 52), (116, false, 54), (117, true, 2), (118, true, 2), (122, true, 2), (123, true, 2), (125, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse25_subset r hr


end ProofLab.Erdos1011N41
