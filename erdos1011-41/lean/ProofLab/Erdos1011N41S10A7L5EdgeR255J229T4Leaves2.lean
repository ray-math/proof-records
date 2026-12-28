import ProofLab.Erdos1011N41S10A7L5EdgeR255J229T4Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R255J229t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 4 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 4 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R255J229t4_sparse2)
    (cert := [(0, true, 640), (5, true, 729), (6, true, 20), (7, true, 20), (8, true, 20), (9, true, 709), (10, true, 620), (11, true, 620), (12, true, 620), (14, true, 729), (15, true, 729), (16, true, 729), (17, true, 729), (18, true, 729), (19, true, 729), (20, true, 729), (21, true, 729), (22, true, 729), (23, true, 419), (24, true, 20), (25, true, 89), (26, true, 20), (27, true, 89), (28, true, 20), (29, true, 89), (30, true, 20), (31, true, 89), (32, true, 20), (33, true, 89), (34, true, 20), (35, true, 89), (36, true, 20), (37, true, 89), (38, true, 310), (39, true, 310), (40, true, 20), (41, true, 310), (42, true, 89), (43, true, 20), (44, true, 89), (45, true, 20), (46, true, 89), (47, true, 20), (48, true, 89), (49, true, 20), (50, true, 89), (51, true, 20), (52, true, 89), (53, true, 20), (54, true, 89), (57, true, 20), (58, true, 89), (59, true, 310), (61, true, 709), (62, true, 620), (63, true, 310), (64, true, 20), (65, true, 970), (66, true, 930), (67, true, 20), (68, true, 89), (69, true, 20), (70, true, 89), (71, true, 20), (72, true, 89), (73, true, 20), (74, true, 89), (75, true, 20), (76, true, 89), (77, true, 20), (78, true, 66), (79, true, 23), (81, true, 20), (82, true, 66), (83, true, 23), (84, true, 709), (86, true, 930), (87, true, 310), (88, true, 310), (89, true, 310), (90, true, 20), (93, true, 310), (94, true, 310), (97, true, 330), (98, true, 600), (100, true, 709), (103, true, 20), (104, true, 89), (105, true, 20), (106, true, 89), (108, true, 20), (109, true, 89), (110, true, 20), (111, true, 89), (113, true, 20), (114, true, 89), (116, true, 20), (117, true, 69), (118, true, 20), (122, true, 620), (124, true, 20), (125, true, 89), (128, true, 310), (129, true, 709), (130, true, 709), (131, true, 709), (132, true, 620), (133, true, 620), (134, true, 620), (135, true, 620), (136, true, 20), (137, true, 89), (138, false, 1019), (139, true, 660), (141, true, 1329), (142, true, 709)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R255J229t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 4 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 4 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R255J229t4_sparse2)
    (cert := [(0, true, 15), (1, true, 20), (2, true, 20), (3, true, 20), (4, true, 5), (9, true, 20), (10, true, 20), (11, true, 20), (12, true, 20), (13, true, 10), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 20), (18, true, 20), (19, true, 20), (20, true, 20), (21, true, 20), (22, true, 20), (38, true, 15), (39, true, 15), (41, true, 15), (55, true, 10), (56, true, 20), (59, true, 15), (60, true, 205), (63, true, 15), (65, true, 15), (80, true, 30), (85, true, 26), (86, true, 19), (87, true, 7), (89, true, 38), (91, true, 2), (92, true, 22), (95, true, 7), (96, true, 3), (97, true, 24), (98, true, 21), (99, true, 19), (100, true, 39), (101, true, 7), (102, true, 3), (107, true, 30), (112, true, 30), (115, true, 30), (119, true, 10), (120, true, 20), (121, true, 30), (123, true, 60), (124, true, 15), (126, true, 15), (127, true, 15), (132, true, 20), (133, true, 20), (134, true, 20), (135, true, 20), (139, false, 205)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
