import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse39
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf78 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse39)
    (cert := [(0, true, 16), (1, true, 10), (2, true, 8), (3, true, 8), (4, true, 20), (5, true, 4), (6, true, 2), (7, true, 2), (8, true, 6), (9, true, 2), (10, true, 2), (11, true, 46), (12, true, 12), (13, true, 4), (16, true, 68), (17, true, 6), (18, true, 8), (19, true, 2), (20, true, 2), (21, true, 56), (22, true, 8), (23, true, 6), (24, true, 2), (25, true, 4), (26, true, 2), (27, true, 6), (28, true, 2), (29, true, 2), (30, true, 6), (31, true, 6), (32, true, 2), (33, true, 4), (34, true, 2), (35, true, 48), (36, true, 24), (37, true, 8), (38, true, 14), (39, true, 14), (40, true, 16), (41, true, 84), (42, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 6), (47, true, 8), (48, true, 6), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 8), (53, true, 8), (54, true, 8), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 4), (59, true, 2), (60, true, 2), (61, true, 8), (62, true, 8), (63, true, 8), (64, true, 2), (65, true, 4), (66, true, 2), (67, true, 2), (68, true, 8), (69, true, 4), (70, true, 4), (71, true, 8), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 4), (76, true, 2), (77, true, 2), (78, true, 8), (79, true, 8), (80, true, 8), (81, true, 2), (82, true, 4), (83, true, 2), (84, true, 2), (85, true, 8), (86, true, 8), (87, true, 8), (88, true, 2), (89, true, 2), (90, true, 2), (91, true, 4), (92, true, 2), (93, true, 8), (94, true, 2), (95, true, 3), (96, true, 14), (97, true, 16), (98, true, 16), (99, true, 14), (100, true, 16), (101, true, 16), (102, true, 72), (103, true, 14), (104, true, 10), (105, true, 8), (106, true, 2), (107, true, 4), (108, true, 2), (109, true, 2), (110, false, 48), (111, false, 24), (113, true, 8), (115, true, 44), (116, false, 6), (117, false, 68), (118, false, 84), (119, false, 46), (120, false, 14), (121, false, 2), (122, true, 64)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse39_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf79 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse39)
    (cert := [(12, true, 1), (14, true, 1), (15, true, 1), (102, true, 1), (120, false, 1), (121, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse39_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
