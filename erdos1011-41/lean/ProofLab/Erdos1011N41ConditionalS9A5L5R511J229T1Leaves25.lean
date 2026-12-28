import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse25
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf50 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse25)
    (cert := [(11, true, 1), (15, true, 1), (16, true, 1), (129, true, 1), (144, false, 1), (145, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse25_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf51 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse25)
    (cert := [(0, true, 48), (1, true, 2), (2, true, 30), (3, true, 27), (4, true, 20), (5, true, 20), (6, true, 2), (7, true, 23), (8, true, 2), (9, true, 23), (10, true, 2), (12, true, 27), (13, true, 27), (14, true, 23), (17, true, 127), (18, true, 33), (19, true, 352), (20, true, 17), (21, true, 8), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 8), (27, true, 25), (28, true, 8), (29, true, 94), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 8), (34, true, 25), (35, true, 8), (36, true, 2), (37, true, 20), (38, true, 2), (39, true, 11), (40, true, 1), (41, true, 2), (42, true, 8), (43, true, 25), (44, true, 18), (45, true, 131), (46, true, 20), (47, true, 119), (48, true, 2), (49, true, 20), (50, true, 8), (51, true, 8), (52, true, 22), (53, true, 20), (54, true, 5), (55, true, 12), (56, true, 13), (57, true, 15), (58, true, 224), (59, true, 2), (60, true, 8), (61, true, 2), (62, true, 8), (63, true, 10), (64, true, 8), (65, true, 15), (66, true, 23), (67, true, 15), (68, true, 2), (69, true, 8), (70, true, 2), (71, true, 8), (72, true, 10), (73, true, 8), (74, true, 15), (75, true, 23), (76, true, 15), (77, true, 2), (78, true, 8), (79, true, 12), (80, true, 8), (81, true, 10), (82, true, 8), (83, true, 15), (84, true, 23), (85, true, 15), (86, true, 8), (87, true, 10), (88, true, 10), (89, true, 8), (90, true, 17), (91, true, 17), (92, true, 25), (93, true, 10), (94, true, 10), (95, true, 10), (96, true, 10), (97, true, 20), (98, true, 10), (99, true, 10), (100, true, 10), (101, true, 25), (102, true, 25), (103, true, 25), (104, true, 10), (105, true, 10), (106, true, 10), (107, true, 10), (108, true, 20), (109, true, 5), (110, true, 5), (111, true, 10), (112, true, 10), (113, true, 25), (114, true, 25), (115, true, 25), (116, true, 10), (117, true, 20), (118, true, 10), (119, true, 20), (120, true, 10), (121, true, 25), (122, true, 10), (123, true, 48), (124, true, 48), (125, true, 42), (126, true, 50), (127, true, 30), (128, true, 40), (129, true, 50), (130, true, 40), (131, true, 134), (132, true, 25), (133, true, 15), (134, true, 8), (135, true, 2), (136, true, 5), (137, false, 131), (138, false, 119), (139, true, 33), (140, false, 352), (141, false, 224), (143, true, 127), (144, true, 54), (145, false, 96)])
    (bcert := [(102, false, 10), (108, false, 10), (116, false, 10), (356, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse25_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
