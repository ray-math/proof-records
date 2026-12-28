import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse416

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf832 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse416)
    (cert := [(0, true, 20), (2, true, 20), (3, true, 20), (4, true, 20), (6, true, 20), (7, true, 20), (8, true, 20), (9, true, 20), (10, true, 7), (11, true, 6), (13, true, 13), (15, true, 20), (16, true, 20), (18, true, 20), (21, true, 13), (24, true, 13), (26, true, 9), (27, true, 1), (28, true, 3), (30, true, 13), (31, true, 20), (32, true, 20), (33, true, 20), (34, true, 20), (35, true, 20), (36, true, 60), (37, true, 20), (38, true, 107), (39, true, 13), (40, true, 20), (44, true, 20), (46, true, 20), (47, true, 13), (49, true, 13), (50, true, 7), (51, true, 6), (54, true, 13), (56, true, 20), (59, true, 20), (60, true, 20), (61, true, 2), (62, true, 11), (63, true, 100), (67, true, 13), (69, true, 13), (71, true, 13), (75, true, 40), (77, true, 6), (79, true, 7), (82, true, 40), (85, true, 20), (86, true, 40), (87, true, 20), (88, true, 12), (89, true, 1), (90, true, 13), (93, true, 13), (96, true, 13), (99, true, 13), (100, true, 3), (101, true, 7), (103, true, 20), (106, true, 20), (107, true, 20), (108, true, 20), (111, true, 60), (112, true, 20), (114, true, 20), (116, true, 20), (117, false, 60), (118, false, 100), (119, true, 107)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse416_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf833 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse416)
    (cert := [(0, true, 180), (1, true, 180), (5, true, 180), (6, true, 180), (7, true, 180), (8, true, 180), (11, true, 63), (12, true, 63), (14, true, 180), (16, true, 120), (17, true, 60), (19, true, 180), (20, true, 63), (22, true, 54), (23, true, 9), (25, true, 63), (29, true, 63), (32, true, 180), (33, true, 180), (34, true, 180), (36, true, 360), (37, true, 180), (39, true, 63), (41, true, 180), (42, true, 80), (43, true, 100), (45, true, 180), (47, true, 63), (48, true, 45), (49, true, 18), (51, true, 45), (52, true, 18), (53, true, 63), (55, true, 20), (56, true, 160), (57, true, 80), (58, true, 100), (60, true, 180), (61, true, 63), (64, true, 180), (65, true, 117), (66, true, 63), (68, true, 63), (70, true, 63), (72, true, 200), (73, true, 20), (74, true, 140), (76, true, 54), (78, true, 9), (80, true, 120), (81, true, 200), (82, true, 40), (83, true, 20), (84, true, 200), (86, true, 360), (87, true, 180), (89, true, 63), (91, true, 63), (92, true, 63), (94, true, 45), (95, true, 18), (97, true, 9), (98, true, 54), (101, true, 63), (102, true, 27), (104, true, 180), (105, true, 180), (107, true, 180), (108, true, 180), (111, true, 360), (112, true, 180), (114, true, 180), (117, false, 360), (118, true, 297)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse416_subset r hr


end ProofLab.Erdos1011N41
