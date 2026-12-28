import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse31
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf62 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse31)
    (cert := [(0, true, 16), (1, true, 5), (3, true, 6), (4, true, 8), (5, true, 25), (6, true, 8), (7, true, 1), (8, true, 6), (9, true, 6), (10, true, 4), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 8), (17, true, 13), (18, true, 4), (19, true, 82), (20, true, 76), (21, true, 4), (22, true, 21), (23, true, 4), (24, true, 4), (25, true, 68), (26, true, 4), (27, true, 8), (28, true, 4), (29, true, 4), (30, true, 4), (31, true, 4), (32, true, 6), (33, true, 4), (34, true, 4), (35, true, 3), (36, true, 8), (37, true, 4), (38, true, 3), (39, true, 61), (40, true, 6), (41, true, 2), (42, true, 6), (43, true, 8), (44, true, 1), (45, true, 6), (46, true, 2), (47, true, 6), (49, true, 9), (50, true, 12), (51, true, 4), (52, true, 8), (53, true, 4), (54, true, 65), (56, true, 4), (57, true, 8), (58, true, 8), (59, true, 8), (60, true, 4), (61, true, 4), (62, true, 3), (63, true, 8), (64, true, 8), (65, true, 8), (66, true, 4), (67, true, 4), (68, true, 8), (69, true, 8), (70, true, 8), (71, true, 4), (72, true, 4), (73, true, 3), (74, true, 8), (75, true, 8), (76, true, 8), (77, true, 4), (78, true, 4), (79, true, 3), (80, true, 8), (81, true, 8), (82, true, 8), (83, true, 4), (84, true, 3), (85, true, 4), (86, true, 3), (87, true, 8), (88, true, 3), (89, true, 12), (90, true, 16), (91, true, 16), (92, true, 12), (93, true, 16), (94, true, 16), (95, true, 25), (96, true, 80), (97, true, 10), (98, true, 8), (99, true, 4), (100, true, 4), (101, true, 2), (103, false, 61), (104, false, 2), (105, true, 76), (106, false, 21), (107, true, 12), (108, false, 82), (109, false, 4), (110, false, 13), (112, false, 72), (113, false, 65)])
    (bcert := [(102, false, 3), (108, false, 3), (116, false, 3), (356, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse31_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf63 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse31)
    (cert := [(0, true, 4), (1, true, 2), (2, true, 1), (3, true, 1), (4, true, 4), (5, true, 8), (6, true, 4), (8, true, 2), (9, true, 2), (17, true, 4), (19, true, 1), (20, true, 13), (22, true, 2), (25, true, 9), (32, true, 2), (35, true, 1), (38, true, 1), (39, true, 3), (40, true, 2), (41, true, 3), (42, true, 2), (45, true, 1), (46, true, 2), (47, true, 2), (48, true, 1), (49, true, 2), (50, true, 4), (55, true, 4), (62, true, 1), (73, true, 1), (79, true, 1), (84, true, 1), (86, true, 1), (88, true, 1), (89, true, 4), (90, true, 4), (91, true, 4), (92, true, 4), (93, true, 4), (94, true, 4), (95, true, 8), (96, true, 13), (97, true, 2), (98, true, 4), (102, true, 2), (103, false, 3), (104, false, 3), (105, true, 13), (106, false, 2), (107, true, 4), (108, false, 1), (110, false, 4), (112, false, 9), (113, true, 4)])
    (bcert := [(102, false, 1), (108, false, 1), (116, false, 1), (356, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse31_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
