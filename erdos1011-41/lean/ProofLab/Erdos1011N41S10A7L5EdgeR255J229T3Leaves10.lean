import ProofLab.Erdos1011N41S10A7L5EdgeR255J229T3Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R255J229t3_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10)
    (cert := [(58, true, 1), (87, true, 1), (88, true, 1), (89, true, 1), (121, false, 1), (123, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R255J229t3_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 3 ++ [⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(617, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(646, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10)
    (cert := [(0, true, 320), (1, true, 370), (2, true, 10), (3, true, 10), (4, true, 360), (5, true, 310), (6, true, 310), (7, true, 370), (8, true, 370), (9, true, 370), (10, true, 860), (11, true, 370), (12, true, 370), (13, true, 370), (14, true, 370), (15, true, 370), (16, true, 128), (17, true, 10), (18, true, 50), (19, true, 10), (20, true, 50), (21, true, 10), (22, true, 50), (23, true, 10), (24, true, 50), (25, true, 10), (26, true, 50), (27, true, 10), (28, true, 50), (29, true, 10), (30, true, 50), (31, true, 184), (32, true, 184), (33, true, 10), (34, true, 58), (35, true, 184), (36, true, 108), (37, true, 10), (38, true, 50), (39, true, 10), (40, true, 50), (41, true, 10), (42, true, 50), (43, true, 10), (44, true, 50), (45, true, 10), (46, true, 50), (47, true, 10), (48, true, 50), (49, true, 10), (50, true, 50), (51, true, 184), (52, true, 310), (53, true, 360), (54, true, 184), (55, true, 10), (56, true, 58), (57, true, 184), (58, true, 236), (59, true, 490), (60, true, 310), (61, true, 10), (62, true, 50), (63, true, 320), (64, true, 14), (65, true, 10), (66, true, 50), (67, true, 10), (68, true, 50), (69, true, 10), (70, true, 50), (71, true, 10), (72, true, 50), (73, true, 10), (74, true, 50), (75, true, 10), (76, true, 50), (77, true, 360), (78, true, 68), (79, true, 426), (80, true, 126), (81, true, 126), (82, true, 242), (83, true, 10), (84, true, 368), (85, true, 136), (86, true, 358), (87, true, 418), (90, true, 10), (91, true, 50), (92, true, 10), (93, true, 50), (94, true, 10), (95, true, 50), (96, true, 10), (97, true, 50), (98, true, 10), (99, true, 50), (100, true, 10), (101, true, 50), (102, true, 310), (103, true, 10), (104, true, 50), (105, true, 29), (106, true, 126), (107, true, 360), (108, true, 360), (109, true, 360), (110, true, 310), (111, true, 310), (112, true, 310), (113, true, 310), (114, true, 10), (115, true, 50), (116, true, 310), (117, true, 360), (118, true, 310), (119, true, 360), (120, false, 490), (121, false, 344), (122, true, 334)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a7l5edge_R255J229t3_sparse10_subset r hr


end ProofLab.Erdos1011N41
