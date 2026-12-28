import ProofLab.Erdos1011N41S10A5L7R247J149T4Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(1448, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1540, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1544, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1413, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(1448, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1540, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1544, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1413, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse4)
    (cert := [(0, true, 10), (1, true, 6), (3, true, 4), (4, true, 10), (6, true, 10), (7, true, 4), (8, true, 6), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 4), (16, true, 5), (18, true, 4), (20, true, 10), (21, true, 10), (25, true, 5), (26, true, 5), (28, true, 4), (29, true, 4), (30, true, 4), (32, true, 4), (34, true, 6), (35, true, 6), (36, true, 2), (37, true, 30), (38, true, 24), (39, true, 5), (41, true, 12), (42, true, 4), (43, true, 5), (44, true, 5), (45, true, 5), (46, true, 5), (48, true, 14), (49, true, 4), (51, true, 4), (53, true, 4), (55, true, 4), (57, true, 14), (59, true, 5), (60, true, 4), (61, true, 4), (62, true, 5), (63, true, 10), (66, true, 4), (67, true, 4), (69, true, 14), (71, true, 5), (73, true, 10), (74, true, 5), (75, true, 5), (77, true, 10), (78, true, 5), (79, true, 4), (81, true, 4), (82, true, 14), (84, true, 2), (85, true, 2), (86, true, 10), (88, true, 4), (89, true, 4), (91, true, 14), (92, true, 14), (95, true, 4), (96, true, 1), (97, true, 10), (98, true, 10), (99, true, 6), (100, true, 20), (109, true, 10), (110, false, 30), (111, false, 24), (112, false, 12), (113, false, 14), (118, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t4_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(1448, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1540, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1544, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1413, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1416, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 4 ++ [⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(1448, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1540, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1544, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1413, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1416, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t4_sparse4)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (9, true, 6), (11, true, 10), (12, true, 10), (13, true, 10), (15, true, 4), (16, true, 5), (17, true, 2), (19, true, 2), (22, true, 10), (23, true, 10), (24, true, 5), (26, true, 5), (27, true, 4), (29, true, 4), (30, true, 4), (31, true, 4), (33, true, 4), (36, true, 10), (40, true, 5), (41, true, 42), (42, true, 4), (43, true, 10), (45, true, 5), (47, true, 5), (48, true, 38), (50, true, 4), (51, true, 2), (52, true, 2), (54, true, 4), (55, true, 2), (56, true, 2), (58, true, 14), (59, true, 5), (60, true, 4), (61, true, 4), (62, true, 5), (64, true, 5), (65, true, 5), (66, true, 4), (68, true, 4), (69, true, 14), (70, true, 5), (72, true, 5), (74, true, 10), (75, true, 5), (76, true, 5), (77, true, 10), (80, true, 4), (81, true, 4), (83, true, 14), (85, true, 4), (86, true, 10), (87, true, 4), (89, true, 4), (90, true, 2), (91, true, 12), (93, true, 14), (94, true, 2), (96, true, 3), (97, true, 10), (98, true, 10), (99, true, 10), (101, true, 20), (109, true, 10), (112, false, 42), (113, false, 38), (119, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t4_sparse4_subset r hr


end ProofLab.Erdos1011N41
