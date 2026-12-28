import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse32
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf64 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse32)
    (cert := [(0, true, 6), (1, true, 1), (2, true, 1), (3, true, 1), (5, true, 2), (6, true, 1), (7, true, 12), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 14), (16, true, 2), (17, true, 10), (18, true, 4), (19, true, 30), (20, true, 2), (21, true, 41), (22, true, 2), (23, true, 2), (24, true, 18), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 4), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 1), (36, true, 2), (37, true, 2), (38, true, 4), (39, true, 3), (40, true, 1), (41, true, 2), (42, true, 26), (43, true, 2), (45, true, 3), (46, true, 2), (47, true, 2), (48, true, 1), (50, true, 4), (51, true, 4), (52, true, 2), (53, true, 2), (54, true, 4), (55, true, 24), (57, true, 2), (58, true, 2), (59, true, 4), (60, true, 4), (61, true, 4), (62, true, 2), (63, true, 1), (64, true, 2), (65, true, 4), (66, true, 4), (67, true, 4), (68, true, 2), (69, true, 2), (70, true, 4), (71, true, 4), (72, true, 4), (73, true, 2), (74, true, 1), (75, true, 2), (76, true, 4), (77, true, 4), (78, true, 4), (79, true, 2), (80, true, 1), (81, true, 2), (82, true, 4), (83, true, 4), (84, true, 4), (85, true, 1), (86, true, 2), (87, true, 1), (88, true, 4), (89, true, 1), (90, true, 4), (91, true, 6), (92, true, 6), (93, true, 4), (94, true, 6), (95, true, 6), (96, true, 28), (97, true, 4), (98, true, 4), (99, true, 2), (100, true, 2), (101, true, 2), (103, false, 1), (104, false, 26), (106, false, 41), (107, true, 4), (108, false, 30), (109, false, 14), (110, false, 12), (111, false, 2), (112, true, 20), (113, false, 24)])
    (bcert := [(102, false, 1), (108, false, 1), (116, false, 1), (356, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse32_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf65 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse32)
    (cert := [(0, true, 4), (2, true, 2), (3, true, 1), (4, true, 1), (5, true, 4), (7, true, 4), (8, true, 2), (9, true, 2), (15, true, 5), (19, true, 1), (21, true, 2), (24, true, 9), (25, true, 4), (33, true, 2), (35, true, 1), (39, true, 1), (40, true, 3), (41, true, 2), (42, true, 3), (43, true, 2), (44, true, 1), (45, true, 2), (46, true, 2), (47, true, 1), (49, true, 2), (51, true, 4), (56, true, 4), (63, true, 1), (74, true, 1), (80, true, 1), (85, true, 1), (87, true, 1), (89, true, 1), (90, true, 4), (91, true, 4), (92, true, 4), (93, true, 4), (94, true, 4), (95, true, 4), (96, true, 9), (97, true, 4), (98, true, 2), (99, true, 4), (102, true, 2), (103, false, 3), (104, false, 3), (106, false, 2), (107, true, 4), (108, false, 1), (109, false, 5), (112, true, 13), (113, true, 4)])
    (bcert := [(102, false, 1), (108, false, 1), (116, false, 1), (356, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse32_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
