import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse37
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf74 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse37)
    (cert := [(0, true, 574), (3, true, 286), (5, true, 462), (6, true, 406), (7, true, 462), (9, true, 288), (10, true, 288), (11, true, 112), (12, true, 112), (13, true, 70), (14, true, 42), (15, true, 462), (16, true, 462), (17, true, 802), (18, true, 112), (19, true, 112), (20, true, 112), (23, true, 462), (28, true, 144), (31, true, 112), (34, true, 144), (36, true, 288), (37, true, 150), (38, true, 288), (39, true, 56), (40, true, 202), (41, true, 230), (43, true, 288), (44, true, 174), (45, true, 28), (46, true, 230), (47, true, 56), (48, true, 462), (49, true, 56), (50, true, 56), (51, true, 56), (52, true, 56), (53, true, 56), (54, true, 112), (55, true, 56), (56, true, 56), (57, true, 56), (58, true, 38), (59, true, 18), (60, true, 56), (61, true, 56), (62, true, 112), (63, true, 56), (64, true, 56), (65, true, 100), (66, true, 44), (67, true, 56), (68, true, 56), (69, true, 56), (70, true, 56), (71, true, 42), (72, true, 70), (73, true, 56), (74, true, 56), (75, true, 56), (76, true, 56), (77, true, 56), (78, true, 56), (79, true, 112), (80, true, 56), (81, true, 56), (82, true, 144), (85, true, 56), (86, true, 56), (87, true, 56), (88, true, 56), (89, true, 112), (90, true, 56), (91, true, 42), (92, true, 14), (93, true, 144), (95, true, 56), (96, true, 56), (97, true, 56), (98, true, 56), (99, true, 112), (100, true, 56), (101, true, 144), (103, true, 56), (104, true, 144), (105, true, 56), (106, true, 56), (107, true, 144), (108, true, 87), (109, true, 574), (110, true, 574), (111, true, 574), (112, true, 112), (113, true, 574), (114, true, 574), (115, true, 574), (116, true, 574), (117, true, 574), (118, true, 462), (119, true, 56), (120, true, 56), (122, false, 150), (123, true, 462), (124, false, 802), (125, true, 462), (126, true, 462)])
    (bcert := [(102, false, 144), (108, false, 144), (116, false, 144), (356, false, 144)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse37_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf75 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse37)
    (cert := [(1, true, 1), (2, true, 1), (4, true, 1), (5, true, 1), (8, true, 5), (9, true, 1), (10, true, 1), (16, true, 1), (21, true, 1), (22, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (27, true, 1), (28, true, 1), (29, true, 1), (30, true, 1), (32, true, 1), (33, true, 1), (34, true, 1), (35, true, 1), (37, true, 9), (38, true, 1), (40, true, 1), (42, true, 8), (46, true, 9), (66, true, 3), (83, true, 2), (84, true, 1), (93, true, 2), (94, true, 1), (101, true, 2), (102, true, 1), (104, true, 3), (107, true, 3), (115, true, 1), (118, true, 1), (121, false, 1), (122, false, 9), (123, true, 1), (125, false, 14)])
    (bcert := [(102, false, 3), (108, false, 3), (110, false, 5), (116, false, 3), (118, false, 5), (356, false, 3), (358, false, 6), (364, false, 5), (366, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse37_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
