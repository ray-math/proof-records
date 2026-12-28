import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse67
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf134 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse67)
    (cert := [(0, true, 13), (1, true, 10), (2, true, 13), (3, true, 10), (4, true, 13), (5, true, 10), (6, true, 10), (7, true, 3), (9, true, 3), (13, true, 3), (16, true, 10), (17, true, 10), (20, true, 3), (23, true, 3), (25, true, 3), (27, true, 10), (29, true, 3), (32, true, 10), (33, true, 24), (35, true, 10), (36, true, 13), (37, true, 10), (38, true, 3), (45, true, 3), (46, true, 2), (47, true, 1), (48, true, 3), (54, true, 3), (55, true, 1), (57, true, 2), (58, true, 3), (63, true, 3), (64, true, 2), (66, true, 1), (67, true, 3), (73, true, 3), (75, true, 2), (76, true, 1), (77, true, 3), (83, true, 3), (85, true, 3), (86, true, 3), (92, true, 2), (93, true, 1), (95, true, 3), (96, true, 3), (100, true, 3), (101, true, 5), (102, true, 13), (103, true, 13), (104, true, 13), (105, true, 13), (106, true, 3), (107, true, 13), (108, true, 13), (109, true, 13), (110, true, 13), (112, true, 3), (114, true, 10), (116, true, 33), (117, false, 24), (118, true, 10), (121, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse67_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf135 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse67)
    (cert := [(0, true, 38), (2, true, 32), (3, true, 18), (4, true, 32), (7, true, 14), (8, true, 6), (9, true, 14), (10, true, 6), (11, true, 24), (12, true, 24), (13, true, 4), (14, true, 10), (15, true, 66), (17, true, 24), (18, true, 68), (19, true, 14), (21, true, 6), (22, true, 14), (24, true, 6), (26, true, 14), (28, true, 18), (30, true, 14), (31, true, 6), (32, true, 18), (33, true, 186), (34, true, 6), (35, true, 24), (36, true, 38), (37, true, 24), (38, true, 14), (39, true, 120), (40, true, 6), (41, true, 6), (42, true, 6), (43, true, 6), (44, true, 2), (45, true, 12), (47, true, 14), (48, true, 20), (49, true, 6), (50, true, 6), (51, true, 6), (52, true, 6), (53, true, 2), (54, true, 12), (55, true, 4), (56, true, 10), (58, true, 20), (59, true, 6), (60, true, 6), (61, true, 6), (62, true, 6), (63, true, 14), (65, true, 14), (67, true, 20), (68, true, 6), (69, true, 6), (70, true, 6), (71, true, 6), (72, true, 14), (74, true, 14), (78, true, 20), (79, true, 6), (80, true, 6), (81, true, 6), (82, true, 6), (83, true, 14), (84, true, 14), (87, true, 20), (88, true, 6), (89, true, 6), (90, true, 6), (91, true, 6), (92, true, 14), (94, true, 14), (96, true, 20), (97, true, 6), (98, true, 6), (99, true, 14), (101, true, 9), (102, true, 32), (103, true, 32), (104, true, 32), (105, true, 32), (106, true, 32), (107, true, 32), (108, true, 38), (109, true, 38), (110, true, 20), (111, true, 18), (112, true, 14), (113, true, 6), (114, true, 18), (116, true, 86), (117, false, 186), (118, true, 24), (119, true, 48), (121, false, 6), (122, false, 66), (123, false, 120), (125, false, 6), (126, false, 68)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse67_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
