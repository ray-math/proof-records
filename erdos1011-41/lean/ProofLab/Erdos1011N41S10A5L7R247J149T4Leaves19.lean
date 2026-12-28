import ProofLab.Erdos1011N41S10A5L7R247J149T4Sparse19

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse19)
    (cert := [(0, true, 18), (2, true, 18), (3, true, 18), (5, true, 18), (11, true, 18), (13, true, 18), (14, true, 18), (24, true, 18), (29, true, 18), (32, true, 18), (37, true, 18), (47, true, 18), (48, true, 18), (49, true, 18), (51, true, 16), (52, true, 2), (57, true, 18), (59, true, 36), (61, true, 18), (66, true, 18), (79, true, 18), (80, true, 4), (81, true, 2), (83, true, 10), (84, true, 20), (86, true, 18), (87, true, 18), (91, true, 2), (92, true, 20), (93, true, 10), (94, true, 2), (95, true, 2), (97, true, 2), (98, true, 20), (100, true, 18), (103, true, 36), (105, true, 18), (108, true, 18), (109, true, 18), (111, true, 18), (113, true, 18), (120, true, 9), (122, true, 18), (124, true, 18), (125, true, 18), (134, true, 36), (135, true, 18), (136, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse19_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse19)
    (cert := [(0, true, 73), (1, true, 19), (4, true, 70), (6, true, 13), (7, true, 34), (8, true, 41), (9, true, 21), (10, true, 73), (11, true, 36), (12, true, 70), (13, true, 70), (14, true, 49), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 3), (23, true, 3), (24, true, 35), (25, true, 3), (26, true, 3), (27, true, 3), (28, true, 3), (30, true, 35), (31, true, 3), (32, true, 35), (33, true, 3), (34, true, 3), (35, true, 3), (36, true, 3), (37, true, 70), (38, true, 3), (39, true, 3), (40, true, 3), (41, true, 3), (42, true, 3), (43, true, 3), (44, true, 3), (45, true, 3), (46, true, 3), (47, true, 70), (48, true, 70), (49, true, 70), (50, true, 73), (52, true, 35), (53, true, 3), (54, true, 3), (55, true, 3), (56, true, 3), (57, true, 35), (58, true, 3), (60, true, 15), (61, true, 35), (62, true, 3), (63, true, 3), (64, true, 3), (65, true, 3), (66, true, 70), (67, true, 3), (68, true, 3), (69, true, 3), (70, true, 3), (71, true, 3), (72, true, 3), (73, true, 3), (74, true, 3), (75, true, 3), (76, true, 3), (77, true, 2), (78, true, 1), (79, true, 35), (81, true, 35), (82, true, 3), (84, true, 67), (85, true, 3), (86, true, 70), (87, true, 35), (88, true, 3), (89, true, 3), (90, true, 3), (92, true, 70), (95, true, 35), (96, true, 3), (99, true, 35), (101, true, 38), (102, true, 3), (103, true, 58), (104, true, 6), (106, true, 3), (107, true, 3), (108, true, 70), (109, true, 70), (110, true, 3), (111, true, 70), (112, true, 3), (113, true, 70), (114, true, 3), (115, true, 3), (116, true, 3), (117, true, 3), (118, true, 3), (119, true, 3), (121, true, 35), (122, true, 73), (123, true, 73), (124, true, 73), (125, true, 73), (126, true, 70), (127, true, 3), (130, false, 3), (132, false, 3), (134, true, 213), (135, true, 70), (136, true, 15)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse19_subset r hr


end ProofLab.Erdos1011N41
