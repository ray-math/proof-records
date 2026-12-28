import ProofLab.Erdos1011N41S10A5L5R253J101T4Sparse18

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse18)
    (cert := [(0, true, 144), (2, true, 26), (4, true, 26), (5, true, 100), (7, true, 126), (10, true, 126), (11, true, 126), (13, true, 18), (14, true, 18), (15, true, 18), (16, true, 18), (17, true, 18), (18, true, 18), (19, true, 18), (20, true, 18), (21, true, 18), (22, true, 18), (23, true, 18), (24, true, 18), (25, true, 18), (26, true, 126), (27, true, 126), (28, true, 18), (29, true, 18), (30, true, 18), (31, true, 18), (32, true, 18), (33, true, 18), (34, true, 18), (36, true, 126), (37, true, 18), (38, true, 18), (39, true, 18), (41, true, 56), (42, true, 70), (43, true, 18), (44, true, 18), (45, true, 18), (46, true, 18), (47, true, 18), (48, true, 18), (49, true, 18), (50, true, 18), (51, true, 126), (52, true, 126), (53, true, 126), (54, true, 702), (57, true, 126), (58, true, 18), (59, true, 18), (60, true, 18), (61, true, 18), (62, true, 18), (63, true, 18), (64, true, 18), (65, true, 126), (66, true, 18), (67, true, 18), (68, true, 18), (69, true, 126), (71, true, 18), (72, true, 18), (73, true, 18), (74, true, 18), (75, true, 18), (76, true, 18), (77, true, 18), (78, true, 18), (79, true, 100), (80, true, 26), (81, true, 26), (82, true, 22), (83, true, 152), (84, true, 52), (86, true, 126), (88, true, 252), (89, true, 18), (90, true, 126), (92, true, 18), (93, true, 18), (94, true, 18), (96, true, 126), (97, true, 18), (98, true, 18), (99, true, 18), (100, true, 126), (102, true, 90), (103, true, 36), (104, true, 126), (106, true, 18), (107, true, 126), (109, true, 74), (111, true, 26), (112, true, 152), (113, true, 8), (114, true, 52), (115, true, 82), (116, true, 18), (117, true, 18), (118, true, 18), (119, true, 63), (120, true, 144), (121, true, 144), (122, true, 144), (123, true, 144), (124, true, 144), (125, true, 100), (126, true, 18), (127, true, 126), (131, false, 126), (132, true, 126), (134, false, 702)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse18_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R253J101t4_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(1012, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R253J101t4_sparse18)
    (cert := [(1, true, 2), (3, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (12, true, 2), (26, true, 2), (27, true, 2), (35, true, 2), (40, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (55, true, 6), (56, true, 4), (65, true, 2), (70, true, 2), (79, true, 2), (83, true, 4), (85, true, 2), (87, true, 4), (91, true, 2), (95, true, 2), (101, true, 2), (102, true, 2), (105, true, 2), (108, true, 2), (109, true, 2), (110, true, 2), (115, true, 2), (119, true, 1), (122, true, 2), (124, true, 2), (125, true, 2), (127, true, 2), (131, false, 2), (132, true, 2), (134, true, 6), (135, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R253J101t4_sparse18_subset r hr


end ProofLab.Erdos1011N41
