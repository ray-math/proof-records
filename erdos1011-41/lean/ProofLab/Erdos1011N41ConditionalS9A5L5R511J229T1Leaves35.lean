import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse35
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf70 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse35)
    (cert := [(0, true, 12), (2, true, 6), (4, true, 20), (5, true, 13), (6, true, 14), (7, true, 14), (8, true, 12), (11, true, 12), (14, true, 56), (17, true, 8), (18, true, 4), (19, true, 20), (20, true, 20), (23, true, 64), (25, true, 12), (29, true, 12), (32, true, 76), (33, true, 7), (34, true, 12), (37, true, 20), (39, true, 7), (40, true, 12), (42, true, 7), (43, true, 66), (44, true, 14), (46, true, 14), (47, true, 1), (48, true, 11), (49, true, 15), (50, true, 6), (51, true, 32), (52, true, 18), (53, true, 3), (56, true, 20), (60, true, 12), (61, true, 12), (63, true, 12), (70, true, 12), (72, true, 12), (73, true, 8), (74, true, 4), (80, true, 7), (82, true, 12), (83, true, 12), (84, true, 12), (92, true, 12), (93, true, 12), (94, true, 12), (101, true, 7), (102, true, 12), (103, true, 12), (104, true, 12), (110, true, 1), (111, true, 6), (112, true, 4), (113, true, 8), (114, true, 12), (115, true, 12), (119, true, 7), (120, true, 7), (121, true, 12), (123, true, 7), (124, true, 3), (125, true, 32), (126, true, 32), (127, true, 32), (128, true, 32), (129, true, 32), (130, true, 32), (131, true, 88), (132, true, 32), (133, true, 32), (134, true, 20), (136, true, 12), (139, false, 66), (143, true, 20), (144, false, 64), (145, false, 56), (146, true, 40), (147, true, 18), (148, true, 83)])
    (bcert := [(102, false, 7), (108, false, 7), (116, false, 7), (356, false, 7)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse35_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf71 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse35)
    (cert := [(0, true, 88), (1, true, 11), (2, true, 18), (3, true, 19), (4, true, 44), (6, true, 38), (7, true, 38), (9, true, 12), (10, true, 32), (12, true, 12), (13, true, 32), (15, true, 76), (16, true, 76), (21, true, 8), (22, true, 4), (23, true, 23), (24, true, 76), (26, true, 330), (27, true, 12), (28, true, 32), (30, true, 12), (31, true, 32), (35, true, 12), (36, true, 32), (38, true, 38), (39, true, 19), (41, true, 12), (42, true, 51), (43, true, 516), (44, true, 38), (45, true, 521), (46, true, 38), (48, true, 32), (49, true, 39), (50, true, 18), (51, true, 38), (52, true, 19), (54, true, 38), (55, true, 12), (56, true, 44), (57, true, 32), (58, true, 32), (59, true, 32), (62, true, 32), (64, true, 12), (65, true, 12), (66, true, 44), (67, true, 32), (68, true, 32), (69, true, 32), (71, true, 13), (72, true, 19), (75, true, 12), (76, true, 12), (77, true, 44), (78, true, 32), (79, true, 32), (81, true, 51), (83, true, 32), (85, true, 12), (86, true, 4), (87, true, 8), (88, true, 44), (89, true, 32), (90, true, 32), (91, true, 32), (93, true, 32), (95, true, 12), (96, true, 12), (97, true, 24), (98, true, 20), (99, true, 32), (100, true, 32), (101, true, 51), (103, true, 32), (105, true, 12), (106, true, 12), (107, true, 44), (108, true, 32), (109, true, 32), (110, true, 51), (114, true, 32), (116, true, 12), (117, true, 12), (118, true, 44), (119, true, 51), (120, true, 51), (122, true, 12), (123, true, 19), (125, true, 56), (126, true, 56), (127, true, 56), (128, true, 56), (129, true, 18), (130, true, 56), (131, true, 88), (132, true, 88), (133, true, 88), (134, true, 44), (135, true, 12), (137, true, 32), (138, true, 6), (139, false, 516), (140, false, 521), (141, true, 76), (142, false, 330), (143, true, 44), (144, false, 23), (145, true, 152), (147, false, 32)])
    (bcert := [(102, false, 19), (108, false, 19), (116, false, 19), (356, false, 19)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse35_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
