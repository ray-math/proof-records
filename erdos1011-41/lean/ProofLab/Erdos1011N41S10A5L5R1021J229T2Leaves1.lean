import ProofLab.Erdos1011N41S10A5L5R1021J229T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R1021J229t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 1021 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(484, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 1021 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(484, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R1021J229t2_sparse1)
    (cert := [(0, true, 15), (9, true, 10), (12, true, 10), (14, true, 10), (15, true, 10), (19, true, 10), (20, true, 10), (21, true, 5), (22, true, 5), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 5), (28, true, 10), (30, true, 5), (31, true, 10), (32, true, 5), (33, true, 1), (34, true, 6), (35, true, 3), (36, true, 10), (37, true, 5), (38, true, 5), (41, true, 10), (42, true, 5), (43, true, 10), (44, true, 55), (45, true, 5), (46, true, 5), (47, true, 5), (48, true, 5), (49, true, 5), (50, true, 5), (51, true, 50), (52, true, 5), (53, true, 5), (54, true, 5), (55, true, 5), (56, true, 5), (57, true, 5), (58, true, 5), (59, true, 5), (60, true, 5), (61, true, 5), (62, true, 25), (63, true, 10), (64, true, 5), (65, true, 2), (66, true, 8), (67, true, 5), (68, true, 5), (69, true, 25), (70, true, 5), (71, true, 5), (72, true, 5), (73, true, 15), (74, true, 5), (75, true, 5), (76, true, 5), (77, true, 5), (78, true, 5), (79, true, 5), (80, true, 5), (81, true, 5), (82, true, 5), (83, true, 5), (84, true, 5), (85, true, 5), (86, true, 5), (87, true, 5), (88, true, 5), (89, true, 5), (90, true, 5), (91, true, 4), (92, true, 6), (93, true, 5), (94, true, 1), (96, true, 8), (97, true, 3), (99, true, 10), (101, true, 5), (102, true, 5), (103, true, 5), (104, true, 5), (105, true, 5), (106, true, 5), (107, true, 5), (108, true, 5), (109, true, 5), (110, true, 5), (111, true, 5), (112, true, 5), (113, true, 5), (114, true, 15), (115, true, 15), (116, true, 15), (117, true, 15), (118, true, 5), (119, true, 15), (120, true, 15), (121, true, 15), (122, true, 15), (123, true, 10), (124, true, 5), (125, false, 25), (127, false, 55), (128, false, 25), (129, false, 50), (130, false, 15), (131, false, 5), (132, false, 5), (133, true, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R1021J229t2_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R1021J229t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 1021 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(484, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 1021 229 2 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(484, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(398, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R1021J229t2_sparse1)
    (cert := [(1, true, 5), (2, true, 5), (3, true, 5), (4, true, 10), (5, true, 5), (6, true, 5), (7, true, 10), (8, true, 5), (9, true, 10), (10, true, 5), (11, true, 5), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 10), (20, true, 10), (27, true, 5), (29, true, 5), (31, true, 10), (35, true, 10), (36, true, 10), (39, true, 10), (40, true, 10), (63, true, 10), (65, true, 2), (66, true, 8), (68, true, 10), (91, true, 2), (92, true, 8), (94, true, 4), (95, true, 4), (96, true, 4), (97, true, 6), (98, true, 4), (100, true, 6), (113, true, 5), (114, true, 10), (116, true, 5), (120, true, 10), (132, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R1021J229t2_sparse1_subset r hr


end ProofLab.Erdos1011N41
