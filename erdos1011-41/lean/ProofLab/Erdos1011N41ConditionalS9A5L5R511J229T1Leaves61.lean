import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse61
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf122 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse61)
    (cert := [(0, true, 74), (1, true, 64), (2, true, 54), (3, true, 64), (4, true, 44), (5, true, 54), (6, true, 54), (8, true, 10), (10, true, 10), (11, true, 10), (12, true, 10), (16, true, 10), (19, true, 10), (22, true, 126), (25, true, 10), (26, true, 10), (31, true, 10), (32, true, 10), (34, true, 10), (35, true, 10), (37, true, 54), (42, true, 10), (43, true, 10), (44, true, 54), (45, true, 80), (46, true, 10), (47, true, 64), (48, true, 74), (49, true, 64), (50, true, 10), (52, true, 54), (57, true, 10), (59, true, 10), (61, true, 10), (63, true, 10), (65, true, 10), (67, true, 10), (70, true, 10), (71, true, 10), (72, true, 10), (75, true, 10), (77, true, 10), (78, true, 10), (85, true, 10), (86, true, 10), (88, true, 10), (91, true, 10), (92, true, 4), (93, true, 4), (95, true, 2), (96, true, 10), (98, true, 10), (100, true, 4), (101, true, 6), (103, true, 10), (105, true, 10), (107, true, 10), (108, true, 10), (114, true, 10), (116, true, 10), (118, true, 10), (121, true, 10), (122, true, 10), (124, true, 10), (126, true, 10), (128, true, 10), (130, true, 10), (132, true, 10), (133, true, 4), (134, true, 6), (135, true, 10), (140, true, 10), (143, true, 2), (144, true, 8), (145, true, 27), (146, true, 74), (147, true, 74), (148, true, 74), (149, true, 20), (150, true, 74), (151, true, 74), (152, true, 74), (153, true, 74), (154, true, 74), (155, true, 54), (156, true, 10), (158, true, 10), (160, true, 54), (162, true, 202), (163, false, 80), (164, false, 126), (165, true, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse61_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf123 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse61)
    (cert := [(0, true, 24), (1, true, 21), (2, true, 8), (3, true, 22), (4, true, 81), (5, true, 8), (7, true, 5), (9, true, 3), (10, true, 8), (11, true, 3), (13, true, 13), (14, true, 5), (15, true, 5), (17, true, 8), (18, true, 68), (20, true, 13), (21, true, 112), (23, true, 117), (24, true, 3), (26, true, 13), (27, true, 5), (28, true, 109), (29, true, 5), (30, true, 8), (32, true, 13), (33, true, 3), (35, true, 13), (36, true, 5), (38, true, 8), (39, true, 5), (40, true, 5), (41, true, 8), (43, true, 13), (44, true, 8), (45, true, 113), (46, true, 2), (47, true, 11), (48, true, 23), (49, true, 10), (50, true, 14), (51, true, 231), (53, true, 5), (54, true, 1), (55, true, 5), (56, true, 5), (58, true, 2), (60, true, 7), (62, true, 3), (64, true, 9), (66, true, 9), (68, true, 14), (69, true, 1), (70, true, 2), (71, true, 2), (73, true, 3), (74, true, 14), (76, true, 14), (78, true, 14), (79, true, 5), (80, true, 5), (81, true, 6), (82, true, 5), (83, true, 5), (84, true, 7), (87, true, 7), (89, true, 8), (90, true, 14), (94, true, 14), (96, true, 14), (97, true, 1), (99, true, 2), (100, true, 2), (102, true, 3), (104, true, 8), (105, true, 6), (106, true, 14), (108, true, 14), (109, true, 5), (110, true, 5), (111, true, 6), (112, true, 5), (113, true, 5), (115, true, 7), (117, true, 7), (119, true, 8), (120, true, 14), (123, true, 14), (124, true, 14), (125, true, 1), (127, true, 2), (128, true, 2), (129, true, 3), (131, true, 14), (133, true, 14), (135, true, 14), (136, true, 5), (137, true, 5), (138, true, 6), (139, true, 5), (141, true, 7), (142, true, 14), (145, true, 4), (146, true, 19), (147, true, 24), (148, true, 24), (149, true, 19), (150, true, 24), (151, true, 24), (152, true, 87), (153, true, 128), (154, true, 16), (155, true, 8), (156, true, 8), (157, true, 5), (158, true, 2), (159, true, 1), (160, true, 8), (162, true, 44), (163, false, 113), (164, true, 117), (165, false, 5), (166, false, 68), (168, false, 114), (169, false, 231), (170, false, 112)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse61_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
