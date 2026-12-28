import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse56
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf112 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse56)
    (cert := [(0, true, 75), (1, true, 30), (2, true, 5), (4, true, 45), (5, true, 70), (7, true, 39), (8, true, 60), (9, true, 55), (10, true, 42), (11, true, 75), (12, true, 112), (14, true, 5), (17, true, 5), (20, true, 5), (24, true, 5), (27, true, 5), (30, true, 5), (33, true, 37), (34, true, 75), (35, true, 35), (36, true, 21), (38, true, 5), (40, true, 31), (41, true, 10), (42, true, 15), (43, true, 70), (44, true, 112), (46, true, 70), (47, true, 5), (48, true, 117), (49, true, 42), (55, true, 5), (56, true, 5), (58, true, 5), (60, true, 5), (63, true, 5), (66, true, 5), (67, true, 5), (68, true, 5), (70, true, 5), (73, true, 5), (75, true, 5), (76, true, 56), (77, true, 5), (79, true, 5), (81, true, 5), (84, true, 5), (87, true, 5), (88, true, 5), (89, true, 5), (91, true, 5), (94, true, 5), (97, true, 5), (98, true, 56), (99, true, 5), (101, true, 5), (103, true, 5), (106, true, 5), (109, true, 5), (110, true, 42), (111, true, 14), (112, true, 5), (114, true, 5), (116, true, 5), (120, true, 5), (123, true, 42), (124, true, 14), (125, true, 5), (126, true, 28), (127, true, 28), (128, true, 5), (131, true, 56), (133, true, 45), (134, true, 70), (135, true, 75), (136, true, 75), (137, true, 75), (138, true, 30), (139, true, 38), (141, true, 75), (142, true, 70), (144, true, 5), (146, true, 70), (147, true, 5), (148, false, 210)])
    (bcert := [(102, false, 56), (108, false, 56), (110, false, 37), (116, false, 56), (356, false, 56), (364, false, 42), (366, false, 168)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse56_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf113 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse56)
    (cert := [(0, true, 26), (3, true, 26), (5, true, 18), (6, true, 26), (7, true, 108), (8, true, 18), (9, true, 140), (13, true, 18), (15, true, 8), (16, true, 18), (17, true, 8), (18, true, 90), (19, true, 18), (21, true, 8), (22, true, 302), (23, true, 18), (24, true, 8), (25, true, 18), (26, true, 122), (28, true, 8), (29, true, 18), (30, true, 2), (31, true, 6), (32, true, 18), (37, true, 18), (39, true, 8), (43, true, 18), (45, true, 40), (47, true, 18), (50, true, 36), (51, true, 44), (52, true, 36), (53, true, 8), (54, true, 242), (57, true, 18), (59, true, 18), (61, true, 18), (62, true, 8), (64, true, 8), (65, true, 8), (67, true, 18), (69, true, 18), (71, true, 18), (72, true, 8), (73, true, 8), (74, true, 8), (78, true, 18), (80, true, 18), (82, true, 18), (83, true, 8), (85, true, 8), (86, true, 8), (88, true, 18), (90, true, 18), (92, true, 18), (93, true, 8), (94, true, 4), (95, true, 4), (96, true, 8), (100, true, 18), (102, true, 18), (104, true, 18), (105, true, 8), (107, true, 8), (108, true, 8), (113, true, 18), (115, true, 18), (117, true, 18), (118, true, 2), (119, true, 6), (121, true, 8), (122, true, 8), (129, true, 18), (130, true, 8), (132, true, 9), (133, true, 44), (134, true, 44), (135, true, 44), (136, true, 44), (137, true, 44), (138, true, 44), (139, true, 134), (140, true, 166), (141, true, 44), (142, true, 18), (143, true, 8), (145, true, 18), (146, true, 18), (148, true, 116), (149, false, 40), (150, false, 302), (151, false, 242), (152, false, 90), (155, false, 122)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse56_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
