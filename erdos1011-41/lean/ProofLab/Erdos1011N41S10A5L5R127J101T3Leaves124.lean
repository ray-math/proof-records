import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse124

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf248 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse124)
    (cert := [(0, true, 38), (1, true, 38), (2, true, 38), (3, true, 38), (4, true, 38), (5, true, 38), (6, true, 38), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 26), (13, true, 18), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 6), (18, true, 44), (19, true, 19), (20, true, 6), (21, true, 19), (22, true, 19), (23, true, 4), (24, true, 2), (25, true, 6), (26, true, 6), (27, true, 38), (28, true, 6), (29, true, 6), (30, true, 44), (31, true, 6), (32, true, 44), (33, true, 44), (34, true, 38), (35, true, 38), (36, true, 324), (38, true, 6), (39, true, 6), (40, true, 6), (41, true, 6), (42, true, 44), (44, true, 19), (45, true, 6), (46, true, 19), (47, true, 38), (48, true, 19), (49, true, 6), (50, true, 6), (53, true, 44), (54, true, 6), (55, true, 6), (56, true, 4), (57, true, 20), (58, true, 20), (59, true, 6), (60, true, 44), (64, true, 44), (65, true, 19), (66, true, 6), (67, true, 19), (68, true, 19), (69, true, 38), (70, true, 6), (71, true, 6), (73, true, 44), (74, true, 6), (75, true, 6), (76, true, 44), (77, true, 6), (78, true, 44), (79, true, 44), (80, true, 6), (81, true, 38), (82, true, 19), (83, true, 6), (84, true, 36), (85, true, 8), (86, true, 19), (87, true, 19), (88, true, 19), (89, true, 19), (90, true, 38), (91, true, 6), (93, true, 44), (96, true, 44), (97, true, 6), (98, true, 44), (99, true, 44), (100, true, 44), (101, true, 6), (102, true, 13), (104, true, 38), (105, true, 32), (106, true, 38), (107, true, 38), (108, true, 38), (109, false, 500), (110, true, 38), (111, true, 38), (112, true, 38), (113, true, 38), (115, true, 38), (116, true, 38), (119, true, 38), (121, false, 324)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse124_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf249 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(804, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse124)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 22), (3, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (13, true, 14), (18, true, 14), (19, true, 11), (21, true, 11), (22, true, 11), (26, true, 6), (27, true, 8), (30, true, 14), (32, true, 14), (33, true, 14), (34, true, 22), (35, true, 22), (37, true, 22), (43, true, 14), (44, true, 11), (46, true, 11), (47, true, 22), (48, true, 11), (51, true, 10), (52, true, 4), (56, true, 12), (57, true, 2), (61, true, 6), (62, true, 8), (63, true, 14), (65, true, 11), (67, true, 11), (68, true, 11), (69, true, 22), (72, true, 14), (76, true, 14), (78, true, 14), (79, true, 14), (81, true, 22), (82, true, 11), (84, true, 8), (85, true, 6), (86, true, 11), (87, true, 11), (88, true, 11), (89, true, 11), (90, true, 22), (92, true, 14), (94, true, 4), (95, true, 10), (98, true, 14), (99, true, 14), (100, true, 14), (102, true, 3), (103, true, 8), (104, true, 22), (105, true, 22), (106, true, 22), (107, true, 22), (108, true, 22), (109, false, 140), (110, true, 22), (111, true, 22), (112, true, 22), (113, true, 22), (115, true, 22), (116, true, 22), (119, true, 22), (121, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse124_subset r hr


end ProofLab.Erdos1011N41
