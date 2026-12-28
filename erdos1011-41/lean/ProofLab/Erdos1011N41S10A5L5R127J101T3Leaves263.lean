import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse263

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf526 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1254, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1254, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse263)
    (cert := [(2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (30, true, 2), (33, true, 2), (34, true, 2), (47, true, 2), (54, true, 26), (57, true, 2), (60, true, 2), (62, true, 2), (72, true, 2), (75, true, 2), (77, true, 2), (78, true, 2), (92, true, 4), (98, true, 4), (99, true, 2), (103, true, 4), (104, true, 2), (113, true, 1), (117, true, 2), (118, true, 2), (120, true, 2), (121, true, 2), (122, true, 2), (123, true, 2), (125, true, 2), (127, true, 2), (128, true, 2), (130, true, 2), (131, false, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse263_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf527 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1254, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1254, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse263)
    (cert := [(0, true, 32), (1, true, 38), (3, true, 38), (9, true, 38), (10, true, 38), (13, true, 38), (14, true, 38), (17, true, 6), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 44), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 26), (28, true, 18), (29, true, 19), (31, true, 4), (32, true, 2), (33, true, 19), (35, true, 19), (36, true, 6), (37, true, 6), (38, true, 44), (39, true, 6), (40, true, 6), (41, true, 10), (42, true, 32), (43, true, 2), (44, true, 6), (45, true, 44), (46, true, 44), (47, true, 38), (48, true, 324), (49, true, 6), (50, true, 6), (51, true, 6), (52, true, 6), (53, true, 44), (55, true, 38), (56, true, 19), (58, true, 6), (59, true, 19), (61, true, 19), (63, true, 6), (64, true, 6), (65, true, 44), (66, true, 6), (67, true, 6), (68, true, 44), (69, true, 6), (70, true, 44), (71, true, 44), (73, true, 19), (74, true, 6), (75, true, 19), (76, true, 19), (79, true, 6), (80, true, 6), (81, true, 44), (82, true, 6), (83, true, 6), (84, true, 44), (85, true, 6), (86, true, 20), (87, true, 24), (88, true, 44), (89, true, 6), (90, true, 19), (91, true, 19), (93, true, 19), (94, true, 6), (95, true, 44), (96, true, 38), (97, true, 19), (100, true, 19), (101, true, 19), (102, true, 19), (105, true, 6), (106, true, 44), (107, true, 44), (108, true, 6), (109, true, 36), (110, true, 8), (111, true, 44), (112, true, 44), (114, true, 6), (115, true, 13), (116, true, 38), (118, true, 38), (119, true, 38), (120, true, 38), (121, true, 38), (122, true, 38), (123, true, 38), (125, true, 38), (126, false, 500), (127, true, 38), (130, true, 38), (131, true, 38), (132, false, 324)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse263_subset r hr


end ProofLab.Erdos1011N41
