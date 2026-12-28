import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Sparse65
import ProofLab.Erdos1011N41ConditionalS9A5L5R511J229T1Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf130 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse65)
    (cert := [(0, true, 50), (1, true, 44), (2, true, 30), (3, true, 44), (4, true, 6), (5, true, 14), (6, true, 6), (8, true, 14), (9, true, 6), (10, true, 30), (11, true, 30), (12, true, 14), (14, true, 14), (17, true, 6), (18, true, 90), (19, true, 14), (20, true, 6), (22, true, 14), (23, true, 30), (24, true, 30), (25, true, 6), (27, true, 14), (28, true, 30), (30, true, 6), (32, true, 14), (33, true, 30), (34, true, 70), (36, true, 6), (37, true, 36), (38, true, 50), (39, true, 36), (40, true, 14), (41, true, 110), (45, true, 6), (46, true, 6), (49, true, 6), (50, true, 14), (51, true, 14), (52, true, 14), (57, true, 6), (58, true, 6), (61, true, 6), (62, true, 14), (63, true, 10), (64, true, 4), (65, true, 14), (69, true, 6), (71, true, 6), (73, true, 6), (74, true, 14), (75, true, 2), (76, true, 12), (78, true, 14), (81, true, 6), (82, true, 6), (83, true, 6), (85, true, 14), (86, true, 14), (88, true, 8), (89, true, 6), (92, true, 6), (93, true, 6), (95, true, 6), (97, true, 14), (98, true, 14), (100, true, 14), (104, true, 6), (105, true, 6), (108, true, 6), (109, true, 14), (111, true, 14), (112, true, 14), (114, true, 6), (115, true, 14), (117, true, 15), (118, true, 50), (119, true, 50), (120, true, 50), (121, true, 20), (122, true, 50), (123, true, 50), (124, true, 50), (125, true, 50), (126, true, 50), (127, true, 30), (128, true, 14), (129, true, 6), (131, true, 30), (133, true, 122), (134, false, 70), (137, true, 60), (138, false, 14), (139, false, 90), (140, false, 110), (142, true, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse65_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s9a5l5_R511J229t1_leaf131 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalS9L5Rows ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse65)
    (cert := [(0, true, 174), (1, true, 174), (2, true, 110), (3, true, 174), (4, true, 10), (5, true, 64), (7, true, 10), (8, true, 64), (9, true, 10), (10, true, 110), (11, true, 110), (12, true, 46), (13, true, 18), (14, true, 92), (15, true, 120), (16, true, 110), (17, true, 10), (18, true, 338), (19, true, 64), (20, true, 10), (21, true, 64), (26, true, 10), (27, true, 64), (29, true, 110), (31, true, 10), (32, true, 64), (33, true, 110), (34, true, 444), (35, true, 10), (37, true, 120), (38, true, 184), (39, true, 120), (40, true, 64), (41, true, 328), (42, true, 10), (43, true, 10), (44, true, 10), (47, true, 10), (48, true, 10), (50, true, 64), (51, true, 64), (53, true, 64), (54, true, 10), (55, true, 10), (56, true, 10), (59, true, 10), (60, true, 10), (62, true, 64), (63, true, 28), (64, true, 36), (65, true, 64), (66, true, 10), (67, true, 10), (68, true, 10), (70, true, 10), (72, true, 10), (74, true, 64), (76, true, 64), (77, true, 64), (79, true, 10), (80, true, 10), (81, true, 10), (82, true, 10), (84, true, 10), (85, true, 64), (86, true, 64), (87, true, 64), (90, true, 10), (91, true, 10), (92, true, 10), (94, true, 10), (96, true, 10), (97, true, 64), (98, true, 64), (99, true, 64), (101, true, 10), (102, true, 10), (103, true, 10), (106, true, 10), (107, true, 10), (109, true, 64), (110, true, 64), (112, true, 64), (113, true, 10), (114, true, 10), (115, true, 14), (116, true, 50), (117, true, 55), (118, true, 174), (119, true, 174), (120, true, 174), (121, true, 184), (122, true, 184), (123, true, 184), (124, true, 184), (125, true, 184), (126, true, 74), (127, true, 110), (128, true, 64), (130, true, 10), (131, true, 110), (133, true, 424), (134, false, 444), (137, true, 220), (138, false, 92), (139, false, 338), (140, false, 328), (141, true, 230)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s9a5l5_R511J229t1_sparse65_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
