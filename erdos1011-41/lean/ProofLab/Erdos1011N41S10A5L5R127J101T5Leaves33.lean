import ProofLab.Erdos1011N41S10A5L5R127J101T5Sparse33

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf66 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse33)
    (cert := [(0, true, 12), (2, true, 10), (3, true, 10), (4, true, 22), (5, true, 11), (6, true, 22), (7, true, 22), (8, true, 11), (9, true, 22), (10, true, 12), (12, true, 12), (13, true, 12), (14, true, 12), (15, true, 12), (17, true, 34), (18, true, 12), (19, true, 12), (20, true, 12), (21, true, 12), (23, true, 34), (24, true, 11), (26, true, 12), (27, true, 11), (28, true, 11), (29, true, 12), (30, true, 12), (33, true, 34), (34, true, 12), (35, true, 12), (38, true, 34), (40, true, 12), (41, true, 34), (42, true, 34), (45, true, 48), (46, true, 12), (47, true, 12), (48, true, 12), (49, true, 12), (51, true, 34), (52, true, 11), (54, true, 12), (55, true, 11), (56, true, 11), (57, true, 12), (58, true, 12), (60, true, 34), (61, true, 12), (62, true, 12), (65, true, 34), (66, true, 6), (67, true, 6), (68, true, 34), (69, true, 34), (73, true, 11), (74, true, 12), (75, true, 11), (76, true, 11), (77, true, 12), (78, true, 2), (79, true, 10), (80, true, 34), (81, true, 12), (82, true, 10), (83, true, 2), (84, true, 34), (85, true, 12), (86, true, 34), (87, true, 8), (88, true, 4), (89, true, 22), (90, true, 12), (91, true, 22), (92, true, 11), (94, true, 12), (97, true, 34), (99, true, 22), (100, true, 11), (101, true, 22), (102, true, 11), (103, true, 12), (104, true, 34), (105, true, 34), (108, true, 10), (109, true, 2), (110, true, 34), (111, true, 34), (114, true, 16), (115, true, 18), (116, true, 1), (117, true, 10), (119, true, 22), (120, true, 22), (121, true, 22), (122, true, 22), (123, true, 22), (126, false, 48), (128, false, 196), (129, true, 22), (130, false, 268), (131, true, 22), (132, true, 22), (133, false, 368)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse33_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t5_leaf67 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 5 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], none, some (0 : Int)⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(27, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t5_sparse33)
    (cert := [(0, true, 4), (1, true, 42), (2, true, 38), (3, true, 38), (4, true, 42), (6, true, 42), (7, true, 42), (9, true, 42), (10, true, 4), (11, true, 4), (13, true, 4), (14, true, 4), (16, true, 4), (17, true, 46), (18, true, 4), (19, true, 4), (20, true, 4), (22, true, 4), (23, true, 46), (25, true, 21), (26, true, 4), (27, true, 21), (28, true, 21), (29, true, 4), (31, true, 4), (32, true, 46), (34, true, 4), (36, true, 4), (37, true, 46), (39, true, 4), (41, true, 46), (43, true, 8), (44, true, 38), (45, true, 16), (46, true, 4), (47, true, 4), (48, true, 4), (50, true, 4), (51, true, 46), (52, true, 21), (53, true, 4), (55, true, 21), (56, true, 21), (57, true, 4), (59, true, 4), (60, true, 46), (61, true, 4), (63, true, 4), (64, true, 46), (66, true, 4), (68, true, 46), (70, true, 42), (71, true, 2), (72, true, 2), (73, true, 21), (74, true, 4), (75, true, 21), (76, true, 21), (77, true, 4), (79, true, 4), (80, true, 46), (81, true, 4), (83, true, 4), (84, true, 46), (85, true, 4), (86, true, 46), (88, true, 6), (89, true, 40), (90, true, 4), (91, true, 21), (92, true, 21), (93, true, 21), (95, true, 4), (96, true, 46), (98, true, 21), (99, true, 42), (101, true, 42), (102, true, 21), (103, true, 4), (104, true, 46), (106, true, 22), (107, true, 24), (109, true, 4), (110, true, 46), (112, true, 38), (113, true, 8), (114, true, 24), (115, true, 22), (117, true, 4), (118, true, 17), (119, true, 42), (120, true, 42), (121, true, 42), (122, true, 42), (123, true, 42), (126, false, 16), (128, false, 346), (129, true, 42), (130, false, 320), (131, true, 42), (132, true, 42), (133, true, 42)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t5_sparse33_subset r hr


end ProofLab.Erdos1011N41
