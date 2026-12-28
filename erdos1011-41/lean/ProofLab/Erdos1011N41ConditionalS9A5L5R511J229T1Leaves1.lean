import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse1
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse1)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 8), (4, true, 40), (5, true, 8), (6, true, 56), (7, true, 4), (10, true, 4), (11, true, 4), (13, true, 4), (15, true, 4), (16, true, 36), (17, true, 4), (19, true, 8), (21, true, 4), (23, true, 28), (24, true, 132), (25, true, 4), (26, true, 4), (28, true, 4), (29, true, 4), (30, true, 4), (32, true, 8), (33, true, 48), (36, true, 4), (37, true, 4), (39, true, 4), (41, true, 4), (43, true, 2), (44, true, 4), (45, true, 4), (46, true, 8), (47, true, 4), (48, true, 60), (49, true, 24), (50, true, 4), (51, true, 4), (52, true, 8), (53, true, 8), (54, true, 12), (56, true, 128), (58, true, 4), (59, true, 4), (60, true, 4), (62, true, 4), (63, true, 4), (64, true, 4), (65, true, 4), (66, true, 4), (68, true, 4), (70, true, 4), (71, true, 4), (73, true, 8), (75, true, 4), (78, true, 4), (79, true, 4), (80, true, 4), (82, true, 4), (83, true, 4), (84, true, 8), (85, true, 8), (87, true, 8), (89, true, 4), (90, true, 4), (92, true, 4), (93, true, 4), (95, true, 4), (96, true, 4), (98, true, 8), (100, true, 4), (102, true, 4), (103, true, 4), (104, true, 4), (105, true, 4), (106, true, 4), (107, true, 8), (109, true, 8), (111, true, 8), (112, true, 4), (113, true, 4), (114, true, 4), (115, true, 4), (117, true, 4), (118, true, 4), (121, true, 8), (122, true, 4), (125, true, 4), (126, true, 4), (127, true, 4), (129, true, 4), (130, true, 8), (131, true, 4), (132, true, 1), (133, true, 12), (134, true, 8), (135, true, 8), (136, true, 8), (137, true, 12), (138, true, 12), (139, true, 44), (140, true, 56), (141, true, 10), (142, true, 4), (144, true, 4), (145, true, 4), (147, true, 2), (148, false, 60), (149, false, 24), (150, false, 132), (151, false, 28), (152, false, 128), (153, true, 8), (154, true, 20), (155, false, 40), (158, false, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse1)
    (cert := [(0, true, 12), (1, true, 8), (2, true, 4), (3, true, 4), (5, true, 12), (8, true, 4), (9, true, 4), (12, true, 4), (14, true, 4), (16, true, 8), (18, true, 4), (20, true, 20), (22, true, 4), (23, true, 48), (24, true, 16), (26, true, 4), (27, true, 4), (31, true, 4), (34, true, 24), (35, true, 4), (36, true, 4), (38, true, 4), (40, true, 4), (42, true, 2), (46, true, 4), (47, true, 4), (48, true, 40), (49, true, 4), (51, true, 8), (53, true, 8), (54, true, 8), (55, true, 12), (56, true, 64), (57, true, 4), (60, true, 8), (61, true, 8), (63, true, 8), (65, true, 4), (67, true, 76), (69, true, 4), (72, true, 8), (74, true, 8), (76, true, 8), (77, true, 4), (81, true, 4), (84, true, 8), (86, true, 8), (88, true, 8), (91, true, 4), (94, true, 4), (96, true, 8), (97, true, 8), (99, true, 8), (101, true, 4), (104, true, 4), (107, true, 8), (108, true, 8), (110, true, 8), (113, true, 4), (116, true, 4), (119, true, 8), (120, true, 8), (123, true, 8), (124, true, 4), (128, true, 4), (130, true, 8), (132, true, 1), (133, true, 12), (134, true, 12), (135, true, 12), (136, true, 10), (137, true, 12), (138, true, 12), (139, true, 40), (140, true, 12), (141, true, 12), (142, true, 4), (143, true, 4), (144, true, 4), (146, true, 2), (148, false, 40), (149, false, 4), (150, false, 16), (151, false, 48), (152, false, 64), (154, true, 28), (155, false, 8), (156, false, 20), (158, true, 28), (159, false, 76)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
