import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse14
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse14)
    (cert := [(0, true, 8), (1, true, 4), (2, true, 8), (3, true, 4), (4, true, 4), (5, true, 24), (6, true, 4), (7, true, 4), (10, true, 4), (11, true, 20), (13, true, 4), (16, true, 44), (18, true, 4), (19, true, 8), (20, true, 4), (21, true, 28), (24, true, 4), (25, true, 24), (31, true, 4), (33, true, 2), (36, true, 4), (37, true, 12), (38, true, 12), (39, true, 4), (40, true, 8), (42, true, 32), (44, true, 4), (46, true, 4), (47, true, 4), (52, true, 4), (54, true, 4), (56, true, 4), (61, true, 4), (62, true, 4), (64, true, 4), (71, true, 4), (73, true, 4), (74, true, 4), (81, true, 4), (82, true, 4), (85, true, 4), (94, true, 4), (96, true, 4), (97, true, 4), (105, true, 4), (107, true, 1), (108, true, 8), (109, true, 8), (110, true, 8), (111, true, 8), (112, true, 8), (113, true, 8), (114, true, 28), (115, true, 32), (116, true, 6), (117, true, 4), (118, true, 4), (120, true, 2), (121, false, 12), (122, false, 12), (123, false, 44), (125, true, 8), (126, true, 40), (127, false, 32), (128, false, 20), (131, false, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse14_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse14)
    (cert := [(0, true, 6), (1, true, 2), (2, true, 4), (3, true, 2), (4, true, 4), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 4), (12, true, 4), (14, true, 4), (15, true, 22), (16, true, 40), (17, true, 2), (18, true, 2), (19, true, 6), (22, true, 2), (23, true, 2), (24, true, 4), (26, true, 6), (27, true, 4), (28, true, 18), (29, true, 2), (30, true, 2), (31, true, 4), (32, true, 2), (34, true, 2), (35, true, 2), (36, true, 4), (37, true, 16), (38, true, 26), (39, true, 2), (40, true, 4), (41, true, 2), (42, true, 62), (43, true, 2), (44, true, 2), (45, true, 2), (47, true, 4), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (53, true, 2), (54, true, 2), (55, true, 4), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (63, true, 2), (64, true, 4), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 4), (74, true, 2), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (81, true, 4), (83, true, 4), (84, true, 4), (86, true, 2), (87, true, 2), (88, true, 2), (89, true, 2), (90, true, 2), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 4), (95, true, 4), (97, true, 4), (98, true, 2), (99, true, 2), (100, true, 2), (101, true, 2), (102, true, 2), (103, true, 2), (104, true, 2), (105, true, 4), (106, true, 2), (107, true, 1), (108, true, 6), (109, true, 6), (110, true, 4), (111, true, 4), (112, true, 6), (113, true, 4), (114, true, 10), (115, true, 4), (116, true, 22), (117, true, 2), (118, true, 2), (119, true, 2), (121, false, 16), (122, false, 26), (123, false, 40), (124, true, 22), (125, true, 4), (126, true, 6), (127, false, 62), (129, false, 4), (131, true, 10), (132, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse14_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
