import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse5
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse5)
    (cert := [(0, true, 10), (1, true, 8), (2, true, 6), (3, true, 8), (4, true, 1), (5, true, 3), (6, true, 2), (7, true, 1), (8, true, 3), (9, true, 2), (10, true, 5), (11, true, 5), (12, true, 1), (13, true, 2), (14, true, 15), (15, true, 30), (16, true, 1), (17, true, 3), (18, true, 2), (19, true, 1), (20, true, 3), (21, true, 2), (22, true, 1), (23, true, 3), (24, true, 6), (25, true, 6), (26, true, 2), (27, true, 4), (28, true, 1), (29, true, 3), (30, true, 2), (31, true, 18), (32, true, 17), (33, true, 1), (34, true, 3), (35, true, 8), (36, true, 8), (37, true, 11), (38, true, 2), (39, true, 40), (40, true, 1), (41, true, 1), (42, true, 3), (43, true, 4), (44, true, 3), (45, true, 2), (46, true, 2), (47, true, 2), (48, true, 11), (50, true, 1), (51, true, 1), (52, true, 3), (53, true, 4), (54, true, 3), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 1), (59, true, 1), (60, true, 3), (61, true, 4), (62, true, 3), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 1), (67, true, 1), (68, true, 2), (69, true, 1), (70, true, 4), (71, true, 3), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 1), (76, true, 1), (77, true, 3), (78, true, 4), (79, true, 3), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 1), (84, true, 1), (85, true, 3), (86, true, 4), (87, true, 3), (88, true, 2), (89, true, 2), (90, true, 2), (91, true, 1), (92, true, 3), (93, true, 2), (94, true, 2), (95, true, 10), (96, true, 10), (97, true, 10), (98, true, 11), (99, true, 11), (100, true, 11), (101, true, 11), (102, true, 11), (103, true, 7), (104, true, 5), (105, true, 2), (106, true, 3), (107, true, 1), (108, true, 1), (110, false, 18), (111, false, 17), (112, false, 30), (113, false, 15), (114, false, 40), (115, true, 8), (116, true, 19), (117, true, 10), (118, true, 12), (119, false, 3), (120, false, 11)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse5)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (3, true, 4), (10, true, 4), (11, true, 4), (24, true, 4), (25, true, 4), (27, true, 2), (32, true, 4), (35, true, 4), (36, true, 4), (37, true, 4), (49, true, 4), (94, true, 1), (95, true, 4), (96, true, 4), (97, true, 4), (98, true, 4), (99, true, 4), (100, true, 4), (101, true, 4), (102, true, 4), (103, true, 2), (104, true, 4), (109, true, 2), (111, false, 4), (115, true, 4), (116, true, 8), (117, true, 8), (118, true, 8), (120, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
