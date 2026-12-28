import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse16
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse16)
    (cert := [(0, true, 16), (1, true, 26), (2, true, 20), (3, true, 20), (4, true, 20), (5, true, 10), (6, true, 6), (8, true, 10), (9, true, 6), (13, true, 10), (14, true, 4), (15, true, 2), (16, true, 20), (17, true, 20), (19, true, 10), (20, true, 68), (21, true, 10), (22, true, 6), (23, true, 16), (24, true, 20), (28, true, 10), (29, true, 6), (33, true, 10), (34, true, 6), (38, true, 10), (40, true, 10), (41, true, 6), (43, true, 218), (44, true, 40), (45, true, 10), (47, true, 6), (48, true, 16), (50, true, 42), (51, true, 10), (53, true, 10), (54, true, 6), (55, true, 16), (57, true, 6), (61, true, 10), (63, true, 10), (64, true, 6), (65, true, 16), (66, true, 2), (67, true, 4), (71, true, 10), (73, true, 10), (74, true, 6), (75, true, 16), (76, true, 6), (80, true, 10), (83, true, 10), (84, true, 6), (85, true, 16), (86, true, 2), (87, true, 4), (90, true, 10), (95, true, 10), (97, true, 6), (98, true, 16), (100, true, 6), (105, true, 10), (108, true, 10), (110, true, 6), (111, true, 16), (112, true, 6), (118, true, 10), (123, true, 6), (125, true, 5), (126, true, 16), (127, true, 16), (128, true, 16), (129, true, 26), (130, true, 16), (131, true, 26), (132, true, 26), (133, true, 26), (134, true, 26), (135, true, 10), (137, true, 6), (139, true, 10), (141, false, 218), (142, false, 40), (143, false, 68), (144, true, 10), (145, true, 16), (146, true, 36), (147, false, 42), (149, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse16_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse16)
    (cert := [(0, true, 24), (1, true, 35), (2, true, 23), (3, true, 20), (4, true, 28), (6, true, 17), (7, true, 3), (9, true, 17), (10, true, 3), (11, true, 20), (12, true, 20), (18, true, 3), (19, true, 85), (20, true, 232), (21, true, 8), (22, true, 12), (23, true, 37), (24, true, 28), (25, true, 3), (26, true, 8), (27, true, 8), (29, true, 20), (30, true, 3), (31, true, 60), (32, true, 8), (33, true, 8), (34, true, 20), (35, true, 3), (36, true, 3), (37, true, 16), (39, true, 8), (40, true, 8), (41, true, 20), (42, true, 3), (43, true, 155), (44, true, 72), (46, true, 4), (47, true, 8), (48, true, 32), (49, true, 8), (50, true, 204), (52, true, 5), (54, true, 12), (56, true, 12), (57, true, 17), (58, true, 8), (59, true, 8), (60, true, 8), (62, true, 5), (64, true, 12), (65, true, 12), (66, true, 17), (68, true, 8), (69, true, 8), (70, true, 8), (72, true, 5), (74, true, 12), (75, true, 12), (76, true, 17), (77, true, 8), (78, true, 8), (79, true, 8), (80, true, 8), (81, true, 8), (82, true, 8), (84, true, 12), (85, true, 20), (86, true, 12), (88, true, 8), (89, true, 8), (91, true, 8), (92, true, 8), (93, true, 8), (94, true, 8), (96, true, 20), (98, true, 20), (99, true, 20), (101, true, 8), (102, true, 8), (103, true, 8), (104, true, 8), (105, true, 8), (106, true, 8), (107, true, 8), (108, true, 8), (109, true, 20), (111, true, 20), (112, true, 20), (113, true, 4), (114, true, 4), (115, true, 8), (116, true, 8), (117, true, 8), (119, true, 8), (120, true, 8), (121, true, 8), (122, true, 20), (124, true, 8), (125, true, 8), (126, true, 40), (127, true, 40), (128, true, 32), (129, true, 40), (130, true, 40), (131, true, 32), (132, true, 40), (133, true, 32), (134, true, 92), (135, true, 20), (136, true, 3), (137, true, 12), (138, true, 5), (140, true, 4), (141, false, 155), (142, false, 72), (143, false, 232), (144, true, 85), (145, true, 32), (146, true, 65), (147, false, 204), (148, true, 40), (149, false, 17), (150, false, 63)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse16_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
