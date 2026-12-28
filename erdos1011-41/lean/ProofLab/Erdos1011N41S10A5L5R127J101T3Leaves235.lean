import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse235

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf470 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(748, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse235)
    (cert := [(0, true, 32), (1, true, 38), (2, true, 38), (3, true, 38), (4, true, 38), (8, true, 38), (9, true, 38), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 20), (16, true, 24), (17, true, 6), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 44), (22, true, 19), (23, true, 6), (25, true, 19), (26, true, 19), (27, true, 6), (28, true, 6), (29, true, 44), (30, true, 6), (31, true, 6), (32, true, 44), (33, true, 4), (34, true, 2), (35, true, 44), (36, true, 38), (37, true, 6), (41, true, 38), (42, true, 324), (43, true, 6), (44, true, 6), (45, true, 6), (46, true, 6), (47, true, 44), (49, true, 19), (50, true, 6), (51, true, 19), (52, true, 19), (54, true, 6), (55, true, 6), (56, true, 44), (57, true, 6), (58, true, 6), (59, true, 44), (60, true, 6), (62, true, 30), (63, true, 14), (64, true, 44), (65, true, 19), (67, true, 6), (69, true, 19), (71, true, 19), (72, true, 6), (73, true, 6), (74, true, 44), (75, true, 6), (76, true, 6), (77, true, 44), (78, true, 6), (79, true, 44), (80, true, 44), (81, true, 6), (82, true, 19), (83, true, 19), (84, true, 19), (85, true, 6), (86, true, 44), (87, true, 19), (88, true, 19), (89, true, 19), (90, true, 19), (91, true, 19), (92, true, 19), (94, true, 4), (95, true, 2), (96, true, 44), (97, true, 44), (98, true, 6), (99, true, 44), (100, true, 44), (102, true, 20), (103, true, 24), (104, true, 6), (105, true, 13), (107, true, 38), (108, true, 38), (109, true, 38), (110, true, 38), (111, true, 38), (113, true, 38), (116, true, 38), (118, true, 38), (119, true, 38), (120, true, 38), (121, false, 462), (123, false, 324), (126, true, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse235_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf471 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], none, some (0 : Int)⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(79, (1 : Int))], none, some (0 : Int)⟩, ⟨[(49, (1 : Int))], none, some (0 : Int)⟩, ⟨[(78, (1 : Int))], none, some (0 : Int)⟩, ⟨[(89, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(742, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(596, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse235)
    (cert := [(0, true, 2), (2, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (15, true, 2), (21, true, 2), (22, true, 1), (24, true, 1), (26, true, 1), (29, true, 2), (32, true, 2), (35, true, 2), (36, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (42, true, 10), (47, true, 2), (48, true, 1), (51, true, 1), (53, true, 1), (56, true, 2), (59, true, 2), (61, true, 2), (64, true, 2), (66, true, 1), (68, true, 1), (70, true, 1), (74, true, 2), (77, true, 2), (79, true, 2), (80, true, 2), (83, true, 2), (84, true, 1), (86, true, 2), (88, true, 1), (89, true, 2), (92, true, 1), (93, true, 2), (96, true, 2), (97, true, 2), (99, true, 2), (101, true, 2), (103, true, 2), (105, true, 1), (106, true, 2), (108, true, 2), (109, true, 2), (110, true, 2), (111, true, 2), (113, true, 2), (114, true, 2), (118, true, 2), (119, true, 2), (120, true, 2), (121, false, 18), (123, false, 10), (124, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse235_subset r hr


end ProofLab.Erdos1011N41
