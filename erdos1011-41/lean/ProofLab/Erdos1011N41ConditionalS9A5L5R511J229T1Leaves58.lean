import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse58
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf116 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse58)
    (cert := [(0, true, 11), (1, true, 9), (2, true, 9), (3, true, 18), (4, true, 9), (5, true, 1), (6, true, 2), (7, true, 1), (8, true, 4), (10, true, 3), (12, true, 1), (13, true, 4), (15, true, 3), (18, true, 5), (19, true, 9), (20, true, 9), (23, true, 70), (24, true, 3), (25, true, 5), (28, true, 3), (29, true, 5), (31, true, 3), (32, true, 1), (33, true, 4), (35, true, 6), (36, true, 3), (37, true, 5), (40, true, 15), (41, true, 30), (42, true, 3), (43, true, 9), (47, true, 11), (48, true, 14), (49, true, 11), (51, true, 63), (52, true, 3), (53, true, 3), (54, true, 5), (55, true, 8), (56, true, 5), (60, true, 3), (61, true, 3), (62, true, 2), (63, true, 3), (64, true, 8), (66, true, 5), (70, true, 3), (71, true, 3), (72, true, 5), (73, true, 8), (74, true, 5), (78, true, 3), (79, true, 3), (80, true, 5), (81, true, 8), (82, true, 5), (86, true, 3), (87, true, 3), (88, true, 5), (89, true, 8), (90, true, 5), (95, true, 3), (96, true, 3), (97, true, 5), (99, true, 8), (100, true, 5), (104, true, 3), (105, true, 5), (107, true, 3), (108, true, 11), (109, true, 11), (110, true, 11), (111, true, 14), (112, true, 8), (113, true, 14), (114, true, 14), (115, true, 14), (116, true, 14), (117, true, 6), (119, true, 5), (120, true, 3), (121, true, 15), (123, true, 36), (124, false, 30), (125, false, 70), (126, false, 63), (128, true, 18), (129, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse58_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf117 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(365, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse58)
    (cert := [(0, true, 39), (1, true, 50), (2, true, 41), (4, true, 41), (6, true, 11), (9, true, 9), (11, true, 11), (14, true, 9), (16, true, 8), (17, true, 3), (19, true, 41), (20, true, 41), (21, true, 6), (22, true, 3), (23, true, 61), (24, true, 11), (26, true, 9), (27, true, 11), (30, true, 9), (31, true, 11), (34, true, 9), (35, true, 30), (36, true, 11), (38, true, 6), (39, true, 3), (41, true, 99), (42, true, 11), (44, true, 30), (45, true, 30), (46, true, 50), (47, true, 30), (48, true, 50), (49, true, 30), (50, true, 9), (51, true, 121), (52, true, 11), (53, true, 11), (55, true, 11), (57, true, 9), (58, true, 9), (59, true, 9), (60, true, 11), (61, true, 11), (65, true, 11), (67, true, 9), (68, true, 9), (69, true, 9), (70, true, 11), (71, true, 11), (73, true, 11), (75, true, 9), (76, true, 9), (77, true, 9), (78, true, 11), (79, true, 11), (81, true, 11), (83, true, 9), (84, true, 9), (85, true, 9), (86, true, 11), (87, true, 11), (89, true, 11), (91, true, 9), (92, true, 9), (93, true, 9), (94, true, 1), (95, true, 10), (96, true, 11), (98, true, 5), (99, true, 6), (101, true, 9), (102, true, 9), (103, true, 9), (104, true, 11), (106, true, 9), (107, true, 15), (108, true, 39), (109, true, 39), (110, true, 39), (111, true, 50), (112, true, 20), (113, true, 50), (114, true, 50), (115, true, 50), (116, true, 50), (117, true, 30), (118, true, 9), (120, true, 11), (123, true, 110), (124, false, 99), (125, false, 61), (126, false, 121), (128, true, 82), (129, true, 110)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse58_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
