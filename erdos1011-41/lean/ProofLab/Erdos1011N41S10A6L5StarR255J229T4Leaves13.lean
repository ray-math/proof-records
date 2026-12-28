import ProofLab.Erdos1011N41S10A6L5StarR255J229T4Sparse13

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse13)
    (cert := [(0, true, 30), (1, true, 30), (5, true, 17), (6, true, 30), (7, true, 30), (8, true, 38), (12, true, 8), (13, true, 6), (14, true, 2), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 4), (19, true, 4), (20, true, 8), (21, true, 15), (22, true, 15), (23, true, 8), (24, true, 15), (25, true, 8), (26, true, 8), (27, true, 8), (28, true, 8), (29, true, 6), (30, true, 2), (31, true, 8), (32, true, 30), (33, true, 8), (34, true, 38), (35, true, 38), (36, true, 38), (37, true, 38), (38, true, 38), (39, true, 38), (40, true, 38), (41, true, 382), (43, true, 15), (45, true, 8), (46, true, 15), (47, true, 15), (48, true, 8), (49, true, 8), (50, true, 8), (51, true, 8), (52, true, 8), (53, true, 8), (54, true, 8), (55, true, 8), (56, true, 8), (57, true, 8), (58, true, 8), (59, true, 2), (60, true, 6), (61, true, 8), (62, true, 8), (63, true, 8), (64, true, 8), (65, true, 8), (66, true, 8), (67, true, 8), (68, true, 38), (70, true, 8), (71, true, 8), (72, true, 15), (73, true, 23), (74, true, 7), (75, true, 8), (76, true, 15), (77, true, 23), (78, true, 7), (79, true, 8), (81, true, 21), (82, true, 9), (83, true, 23), (84, true, 15), (85, true, 7), (86, true, 30), (87, true, 8), (88, true, 8), (89, true, 8), (90, true, 8), (91, true, 8), (92, true, 8), (93, true, 8), (94, true, 38), (96, true, 8), (97, true, 8), (98, true, 8), (99, true, 8), (100, true, 8), (101, true, 38), (103, true, 8), (104, true, 8), (105, true, 10), (106, true, 6), (107, true, 22), (109, true, 8), (110, true, 38), (113, true, 30), (114, true, 15), (115, true, 30), (116, true, 30), (117, true, 38), (118, true, 8), (119, true, 8), (120, true, 38), (121, true, 38), (122, true, 38), (123, true, 30), (124, true, 8), (127, true, 266), (129, false, 382)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse13_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse13)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (21, true, 5), (22, true, 5), (24, true, 5), (32, true, 10), (34, true, 10), (38, true, 10), (39, true, 10), (40, true, 10), (42, true, 10), (43, true, 5), (44, true, 20), (46, true, 5), (47, true, 5), (69, true, 10), (72, true, 6), (73, true, 6), (74, true, 3), (76, true, 6), (77, true, 6), (78, true, 3), (80, true, 1), (81, true, 11), (83, true, 5), (84, true, 5), (85, true, 5), (86, true, 10), (95, true, 10), (102, true, 10), (108, true, 10), (111, true, 10), (112, true, 10), (114, true, 5), (117, true, 10), (118, true, 10), (119, true, 10), (120, true, 10), (121, true, 10), (122, true, 10), (127, true, 40), (129, true, 10), (130, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse13_subset r hr


end ProofLab.Erdos1011N41
