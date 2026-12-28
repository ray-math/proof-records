import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse66

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf132 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(1294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1542, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1416, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1165, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1550, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(1294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1542, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1416, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1165, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1550, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse66)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (12, true, 4), (17, true, 5), (18, true, 2), (20, true, 2), (21, true, 5), (24, true, 5), (25, true, 4), (27, true, 4), (29, true, 4), (30, true, 4), (32, true, 10), (33, true, 4), (34, true, 10), (35, true, 10), (36, true, 10), (37, true, 54), (38, true, 2), (40, true, 5), (41, true, 4), (43, true, 5), (44, true, 10), (45, true, 5), (46, true, 5), (48, true, 5), (49, true, 34), (50, true, 4), (52, true, 4), (53, true, 4), (56, true, 4), (58, true, 4), (59, true, 10), (60, true, 5), (62, true, 4), (64, true, 4), (65, true, 10), (68, true, 5), (69, true, 4), (71, true, 4), (72, true, 14), (75, true, 5), (77, true, 10), (78, true, 5), (79, true, 5), (81, true, 10), (84, true, 5), (86, true, 4), (87, true, 4), (89, true, 14), (90, true, 4), (91, true, 6), (92, true, 8), (94, true, 4), (95, true, 14), (98, true, 14), (99, true, 4), (100, true, 1), (102, true, 10), (103, true, 6), (104, true, 10), (105, true, 10), (107, true, 30), (108, true, 20), (112, false, 54), (116, false, 2), (117, false, 34), (123, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse66_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf133 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(1294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1542, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1416, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1165, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1550, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1293, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(1294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1542, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1416, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1165, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1550, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1293, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse66)
    (cert := [(0, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 1), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 1), (19, true, 1), (22, true, 1), (23, true, 1), (26, true, 1), (28, true, 1), (29, true, 1), (31, true, 1), (32, true, 1), (33, true, 2), (37, true, 8), (38, true, 8), (39, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 2), (46, true, 1), (47, true, 1), (49, true, 7), (51, true, 1), (52, true, 1), (54, true, 1), (55, true, 1), (57, true, 3), (61, true, 1), (63, true, 1), (64, true, 1), (65, true, 1), (66, true, 1), (67, true, 1), (70, true, 1), (71, true, 1), (73, true, 2), (74, true, 1), (75, true, 1), (76, true, 2), (77, true, 1), (80, true, 1), (82, true, 1), (83, true, 2), (85, true, 1), (87, true, 1), (88, true, 3), (90, true, 1), (93, true, 3), (94, true, 1), (96, true, 3), (97, true, 3), (99, true, 1), (101, true, 1), (102, true, 2), (104, true, 2), (105, true, 2), (106, true, 6), (108, true, 3), (112, false, 8), (116, false, 8), (117, false, 7), (119, true, 1), (124, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse66_subset r hr


end ProofLab.Erdos1011N41
