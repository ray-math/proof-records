import ProofLab.Erdos1011N41S10A5L5R253J101T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse1)
    (cert := [(0, true, 6), (1, true, 12), (2, true, 9), (3, true, 9), (4, true, 9), (5, true, 9), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 6), (10, true, 12), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 5), (15, true, 6), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 3), (28, true, 3), (29, true, 6), (30, true, 11), (31, true, 6), (32, true, 6), (33, true, 11), (34, true, 6), (35, true, 11), (36, true, 5), (39, true, 5), (40, true, 17), (41, true, 6), (42, true, 3), (43, true, 6), (44, true, 6), (45, true, 6), (46, true, 6), (47, true, 6), (48, true, 6), (49, true, 6), (50, true, 6), (51, true, 71), (52, true, 6), (53, true, 3), (54, true, 3), (55, true, 6), (56, true, 11), (57, true, 6), (58, true, 6), (59, true, 11), (60, true, 6), (61, true, 11), (62, true, 4), (63, true, 1), (64, true, 1), (65, true, 4), (66, true, 17), (67, true, 6), (68, true, 3), (69, true, 6), (70, true, 6), (71, true, 6), (72, true, 6), (73, true, 6), (74, true, 6), (75, true, 6), (76, true, 6), (77, true, 11), (78, true, 3), (79, true, 9), (80, true, 3), (81, true, 9), (82, true, 11), (83, true, 5), (86, true, 4), (87, true, 1), (88, true, 17), (89, true, 6), (90, true, 11), (91, true, 5), (93, true, 1), (94, true, 2), (95, true, 2), (96, true, 17), (97, true, 6), (98, true, 5), (99, true, 17), (100, true, 11), (105, true, 5), (106, true, 6), (108, true, 3), (109, true, 3), (110, true, 6), (111, true, 6), (112, true, 6), (113, true, 6), (114, true, 2), (115, true, 1), (117, true, 6), (118, true, 6), (119, true, 12), (120, true, 7), (121, true, 12), (122, true, 6), (123, true, 6), (124, false, 71), (125, false, 12), (126, false, 39), (127, true, 6), (128, false, 129), (129, true, 6), (130, false, 215), (131, false, 42), (132, false, 19)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩, ⟨[(48, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩, ⟨[(35, (1 : Int))], some (1 : Int), none⟩, ⟨[(15, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse1)
    (cert := [(0, true, 22), (1, true, 44), (2, true, 33), (3, true, 33), (4, true, 33), (5, true, 33), (6, true, 44), (7, true, 44), (8, true, 44), (9, true, 22), (10, true, 44), (11, true, 22), (12, true, 22), (13, true, 22), (14, true, 10), (15, true, 22), (16, true, 22), (17, true, 22), (18, true, 22), (19, true, 22), (20, true, 22), (21, true, 22), (22, true, 22), (23, true, 22), (24, true, 22), (25, true, 22), (26, true, 22), (27, true, 11), (28, true, 11), (29, true, 22), (30, true, 32), (31, true, 22), (32, true, 22), (33, true, 32), (34, true, 22), (35, true, 32), (37, true, 4), (38, true, 6), (39, true, 10), (40, true, 54), (41, true, 22), (42, true, 11), (43, true, 22), (44, true, 22), (45, true, 22), (46, true, 22), (47, true, 22), (48, true, 22), (49, true, 22), (50, true, 22), (51, true, 227), (52, true, 22), (53, true, 11), (54, true, 11), (55, true, 22), (56, true, 32), (57, true, 22), (58, true, 22), (59, true, 32), (60, true, 22), (61, true, 32), (63, true, 10), (65, true, 10), (66, true, 54), (67, true, 22), (68, true, 11), (69, true, 22), (70, true, 22), (71, true, 22), (72, true, 22), (73, true, 22), (74, true, 22), (75, true, 22), (76, true, 22), (77, true, 32), (78, true, 11), (79, true, 33), (80, true, 11), (81, true, 33), (82, true, 32), (84, true, 10), (85, true, 2), (86, true, 8), (88, true, 54), (89, true, 22), (90, true, 32), (92, true, 10), (93, true, 10), (96, true, 54), (97, true, 22), (98, true, 10), (99, true, 54), (101, true, 8), (102, true, 2), (103, true, 22), (104, true, 14), (106, true, 16), (107, true, 2), (108, true, 11), (109, true, 11), (110, true, 22), (111, true, 22), (112, true, 22), (113, true, 22), (115, true, 10), (116, true, 1), (117, true, 22), (118, true, 22), (119, true, 44), (120, true, 34), (121, true, 44), (122, true, 22), (123, true, 22), (124, false, 227), (125, false, 44), (126, false, 143), (127, true, 22), (128, false, 473), (129, true, 22), (130, false, 705), (131, false, 154), (132, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse1_subset r hr


end ProofLab.Erdos1011N41
