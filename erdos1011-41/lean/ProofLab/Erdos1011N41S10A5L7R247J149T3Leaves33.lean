import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse33

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf66 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(870, (1 : Int))], none, some (0 : Int)⟩, ⟨[(900, (1 : Int))], none, some (0 : Int)⟩, ⟨[(556, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse33)
    (cert := [(0, true, 26), (1, true, 26), (2, true, 34), (3, true, 26), (5, true, 26), (7, true, 34), (8, true, 34), (9, true, 34), (10, true, 8), (11, true, 8), (13, true, 8), (15, true, 8), (17, true, 8), (18, true, 8), (19, true, 13), (21, true, 8), (23, true, 8), (24, true, 13), (26, true, 8), (27, true, 5), (28, true, 8), (30, true, 8), (32, true, 26), (33, true, 8), (35, true, 2), (36, true, 6), (37, true, 2), (38, true, 2), (40, true, 4), (41, true, 8), (42, true, 34), (44, true, 26), (45, true, 34), (46, true, 34), (47, true, 34), (49, true, 29), (50, true, 212), (51, true, 40), (53, true, 8), (54, true, 13), (55, true, 8), (56, true, 8), (57, true, 8), (59, true, 3), (60, true, 8), (61, true, 13), (62, true, 13), (64, true, 8), (66, true, 8), (68, true, 8), (70, true, 8), (71, true, 34), (72, true, 8), (74, true, 8), (76, true, 8), (77, true, 26), (78, true, 8), (79, true, 13), (81, true, 8), (82, true, 8), (84, true, 34), (85, true, 5), (88, true, 8), (89, true, 34), (90, true, 13), (91, true, 8), (93, true, 8), (94, true, 8), (95, true, 26), (96, true, 5), (97, true, 8), (99, true, 13), (100, true, 21), (101, true, 5), (102, true, 13), (103, true, 8), (105, true, 34), (106, true, 34), (107, true, 34), (109, true, 8), (110, true, 18), (111, true, 6), (112, true, 2), (113, true, 13), (114, true, 26), (116, true, 34), (117, true, 34), (118, true, 26), (119, true, 8), (121, true, 11), (123, false, 212), (124, true, 42), (126, true, 63), (128, true, 26), (129, false, 40), (132, true, 94)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse33_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf67 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse33)
    (cert := [(0, true, 26), (2, true, 36), (3, true, 16), (4, true, 26), (5, true, 26), (6, true, 10), (7, true, 36), (8, true, 36), (9, true, 36), (10, true, 10), (11, true, 8), (12, true, 2), (14, true, 10), (15, true, 10), (16, true, 4), (17, true, 6), (18, true, 10), (19, true, 7), (20, true, 6), (21, true, 10), (22, true, 10), (24, true, 13), (25, true, 8), (26, true, 2), (28, true, 7), (29, true, 6), (31, true, 10), (32, true, 26), (33, true, 10), (34, true, 4), (35, true, 6), (39, true, 10), (41, true, 20), (42, true, 36), (43, true, 36), (47, true, 36), (48, true, 36), (49, true, 17), (50, true, 328), (52, true, 26), (53, true, 10), (54, true, 13), (55, true, 10), (56, true, 10), (58, true, 23), (60, true, 10), (61, true, 13), (63, true, 13), (64, true, 10), (65, true, 10), (67, true, 10), (69, true, 10), (71, true, 36), (72, true, 10), (73, true, 10), (75, true, 10), (77, true, 26), (78, true, 10), (80, true, 13), (81, true, 10), (82, true, 10), (83, true, 19), (86, true, 20), (87, true, 10), (89, true, 36), (90, true, 13), (91, true, 10), (92, true, 10), (94, true, 3), (95, true, 26), (96, true, 10), (97, true, 10), (98, true, 13), (100, true, 26), (102, true, 13), (103, true, 10), (104, true, 36), (106, true, 36), (107, true, 10), (108, true, 26), (110, true, 26), (111, true, 10), (113, true, 13), (114, true, 26), (115, true, 26), (116, true, 10), (117, true, 36), (118, true, 26), (119, true, 10), (121, true, 23), (123, false, 328), (124, true, 92), (126, true, 89), (128, true, 26), (129, true, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse33_subset r hr


end ProofLab.Erdos1011N41
