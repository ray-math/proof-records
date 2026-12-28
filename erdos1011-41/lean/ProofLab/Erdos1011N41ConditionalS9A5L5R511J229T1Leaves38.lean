import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse38
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf76 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse38)
    (cert := [(2, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (9, true, 5), (10, true, 1), (11, true, 6), (23, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 1), (43, true, 1), (44, true, 1), (45, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 3), (52, true, 6), (53, true, 7), (55, true, 1), (56, true, 6), (57, true, 5), (82, true, 3), (99, true, 3), (107, true, 3), (115, true, 1), (116, true, 1), (117, true, 1), (119, true, 2), (120, true, 1), (123, true, 3), (133, true, 1), (134, true, 1), (139, false, 3), (140, false, 7), (141, true, 1), (144, false, 14)])
    (bcert := [(102, false, 3), (108, false, 3), (110, false, 5), (116, false, 3), (356, false, 3), (364, false, 6), (366, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse38_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf77 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse38)
    (cert := [(0, true, 48), (1, true, 44), (5, true, 24), (6, true, 44), (7, true, 144), (8, true, 24), (12, true, 8), (13, true, 4), (14, true, 12), (15, true, 4), (16, true, 20), (17, true, 8), (18, true, 4), (19, true, 4), (20, true, 112), (21, true, 20), (22, true, 176), (23, true, 188), (24, true, 4), (25, true, 24), (26, true, 20), (27, true, 8), (28, true, 164), (29, true, 8), (30, true, 12), (31, true, 20), (32, true, 4), (33, true, 20), (34, true, 8), (41, true, 18), (42, true, 8), (44, true, 8), (46, true, 12), (47, true, 20), (51, true, 60), (53, true, 228), (54, true, 4), (58, true, 28), (59, true, 48), (60, true, 28), (61, true, 20), (62, true, 228), (63, true, 8), (64, true, 8), (65, true, 8), (66, true, 4), (67, true, 12), (68, true, 4), (69, true, 12), (70, true, 12), (71, true, 20), (72, true, 4), (73, true, 4), (74, true, 4), (75, true, 20), (76, true, 20), (77, true, 20), (78, true, 8), (79, true, 8), (80, true, 8), (81, true, 8), (82, true, 8), (83, true, 12), (84, true, 12), (85, true, 12), (86, true, 20), (87, true, 20), (88, true, 20), (89, true, 4), (90, true, 4), (91, true, 4), (92, true, 20), (93, true, 20), (94, true, 20), (95, true, 8), (96, true, 8), (97, true, 8), (98, true, 8), (100, true, 8), (101, true, 12), (102, true, 12), (103, true, 12), (104, true, 20), (105, true, 20), (106, true, 20), (108, true, 4), (109, true, 4), (110, true, 4), (111, true, 20), (112, true, 20), (113, true, 20), (114, true, 8), (115, true, 8), (118, true, 8), (119, true, 8), (121, true, 12), (122, true, 20), (124, true, 9), (125, true, 40), (126, true, 48), (127, true, 48), (128, true, 40), (129, true, 48), (130, true, 48), (131, true, 152), (132, true, 204), (133, true, 30), (134, true, 24), (135, true, 12), (136, true, 8), (137, true, 4), (138, true, 6), (139, false, 60), (140, false, 228), (141, true, 188), (142, true, 24), (144, true, 104), (145, false, 12), (146, false, 176), (147, false, 228), (148, false, 8), (149, false, 112), (151, false, 172)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse38_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
