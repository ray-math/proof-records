import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse24
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf48 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse24)
    (cert := [(0, true, 6), (1, true, 4), (4, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 4), (12, true, 8), (13, true, 4), (14, true, 18), (15, true, 43), (16, true, 2), (17, true, 2), (18, true, 10), (19, true, 4), (20, true, 2), (21, true, 4), (22, true, 2), (23, true, 14), (26, true, 2), (27, true, 4), (28, true, 2), (29, true, 2), (30, true, 1), (32, true, 2), (33, true, 4), (34, true, 3), (35, true, 25), (36, true, 2), (37, true, 22), (38, true, 2), (39, true, 2), (40, true, 1), (41, true, 2), (42, true, 2), (44, true, 1), (45, true, 2), (46, true, 2), (47, true, 53), (48, true, 2), (49, true, 2), (50, true, 1), (51, true, 1), (52, true, 2), (53, true, 2), (54, true, 4), (55, true, 2), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 4), (62, true, 2), (63, true, 2), (64, true, 1), (66, true, 2), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 4), (71, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 4), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 3), (84, true, 2), (85, true, 2), (86, true, 2), (87, true, 4), (88, true, 4), (89, true, 4), (90, true, 2), (91, true, 2), (92, true, 2), (93, true, 2), (94, true, 3), (95, true, 2), (96, true, 2), (97, true, 2), (98, true, 4), (99, true, 4), (100, true, 4), (101, true, 2), (102, true, 3), (103, true, 2), (104, true, 3), (106, true, 2), (107, true, 4), (108, true, 1), (109, true, 6), (110, true, 6), (111, true, 4), (112, true, 6), (113, true, 6), (114, true, 4), (115, true, 14), (116, true, 4), (117, true, 16), (118, true, 2), (119, true, 2), (120, true, 2), (122, false, 25), (123, false, 22), (125, false, 43), (126, false, 53), (127, false, 8), (128, true, 18), (131, true, 14), (132, false, 14)])
    (bcert := [(102, false, 1), (108, false, 1), (116, false, 1), (356, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse24_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf49 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse24)
    (cert := [(0, true, 15), (1, true, 7), (2, true, 2), (3, true, 1), (4, true, 15), (5, true, 15), (6, true, 1), (7, true, 8), (8, true, 8), (12, true, 17), (15, true, 4), (18, true, 32), (19, true, 15), (24, true, 15), (25, true, 15), (29, true, 8), (30, true, 1), (31, true, 3), (34, true, 4), (35, true, 11), (36, true, 8), (37, true, 7), (38, true, 8), (40, true, 5), (41, true, 7), (42, true, 8), (43, true, 6), (45, true, 6), (64, true, 3), (65, true, 1), (83, true, 4), (94, true, 4), (102, true, 4), (104, true, 3), (105, true, 1), (108, true, 4), (109, true, 15), (110, true, 15), (111, true, 15), (112, true, 15), (113, true, 15), (114, true, 15), (115, true, 32), (116, true, 15), (117, true, 7), (118, true, 15), (121, true, 7), (122, false, 11), (123, false, 7), (125, false, 4), (127, false, 17), (131, true, 47), (132, true, 30)])
    (bcert := [(102, false, 4), (108, false, 4), (116, false, 4), (356, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse24_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
