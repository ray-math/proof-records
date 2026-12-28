import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse59
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf118 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse59)
    (cert := [(0, true, 16), (1, true, 20), (2, true, 10), (3, true, 20), (4, true, 46), (5, true, 6), (6, true, 4), (7, true, 6), (8, true, 6), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 4), (14, true, 6), (15, true, 68), (16, true, 78), (17, true, 6), (18, true, 10), (19, true, 6), (20, true, 10), (21, true, 6), (22, true, 36), (25, true, 10), (26, true, 10), (28, true, 6), (30, true, 10), (31, true, 10), (32, true, 50), (33, true, 6), (34, true, 16), (35, true, 26), (36, true, 16), (37, true, 10), (38, true, 150), (39, true, 6), (40, true, 6), (41, true, 6), (43, true, 10), (45, true, 10), (46, true, 10), (47, true, 6), (48, true, 4), (49, true, 2), (50, true, 4), (51, true, 2), (52, true, 10), (55, true, 10), (56, true, 10), (57, true, 6), (58, true, 6), (59, true, 6), (60, true, 10), (61, true, 10), (62, true, 10), (63, true, 6), (64, true, 6), (65, true, 6), (66, true, 10), (67, true, 10), (68, true, 10), (69, true, 6), (70, true, 6), (71, true, 6), (72, true, 10), (74, true, 10), (75, true, 10), (76, true, 6), (77, true, 6), (79, true, 6), (80, true, 10), (82, true, 10), (83, true, 10), (84, true, 6), (87, true, 10), (88, true, 5), (89, true, 26), (90, true, 26), (91, true, 26), (92, true, 26), (93, true, 26), (94, true, 26), (95, true, 26), (96, true, 26), (97, true, 62), (98, true, 10), (99, true, 10), (100, true, 6), (101, true, 10), (103, true, 58), (104, false, 50), (105, false, 78), (106, false, 150), (107, true, 20), (108, false, 6), (109, false, 68), (110, false, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse59_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf119 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse59)
    (cert := [(0, true, 4), (1, true, 7), (2, true, 6), (3, true, 7), (5, true, 3), (7, true, 1), (8, true, 3), (9, true, 1), (11, true, 6), (12, true, 6), (13, true, 1), (15, true, 8), (16, true, 10), (17, true, 3), (18, true, 1), (19, true, 3), (20, true, 1), (21, true, 3), (23, true, 6), (24, true, 6), (25, true, 1), (26, true, 6), (27, true, 2), (28, true, 1), (29, true, 1), (31, true, 6), (32, true, 5), (33, true, 3), (34, true, 9), (35, true, 10), (36, true, 9), (37, true, 1), (38, true, 29), (39, true, 3), (40, true, 3), (41, true, 3), (42, true, 1), (44, true, 1), (46, true, 1), (47, true, 3), (48, true, 3), (50, true, 1), (51, true, 2), (53, true, 1), (54, true, 1), (56, true, 1), (57, true, 3), (58, true, 3), (59, true, 3), (60, true, 1), (61, true, 1), (62, true, 1), (63, true, 3), (64, true, 3), (65, true, 3), (66, true, 1), (67, true, 1), (68, true, 1), (69, true, 3), (70, true, 3), (71, true, 3), (72, true, 1), (73, true, 1), (75, true, 1), (76, true, 3), (78, true, 3), (79, true, 3), (81, true, 1), (82, true, 1), (83, true, 1), (84, true, 2), (85, true, 1), (86, true, 1), (88, true, 3), (89, true, 10), (90, true, 10), (91, true, 10), (92, true, 10), (93, true, 10), (94, true, 10), (95, true, 10), (96, true, 10), (97, true, 10), (98, true, 6), (99, true, 1), (100, true, 3), (101, true, 6), (103, true, 28), (104, false, 5), (105, false, 10), (106, false, 29), (107, true, 12), (108, false, 3), (109, false, 8), (110, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse59_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
