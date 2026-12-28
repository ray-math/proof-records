import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Sparse11
import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse11)
    (cert := [(0, true, 36), (2, true, 19), (3, true, 1), (4, true, 11), (5, true, 32), (6, true, 12), (7, true, 20), (8, true, 12), (9, true, 36), (10, true, 21), (11, true, 16), (12, true, 6), (13, true, 6), (14, true, 18), (19, true, 6), (20, true, 4), (21, true, 12), (22, true, 8), (23, true, 4), (24, true, 4), (25, true, 6), (26, true, 16), (27, true, 2), (29, true, 9), (30, true, 5), (31, true, 7), (32, true, 32), (33, true, 6), (34, true, 16), (36, true, 6), (37, true, 4), (39, true, 15), (40, true, 3), (42, true, 12), (46, true, 12), (47, true, 62), (53, true, 3), (54, true, 1), (55, true, 11), (60, true, 12), (61, true, 48), (64, true, 4), (65, true, 20), (67, true, 4), (69, true, 4), (70, true, 2), (71, true, 9), (73, true, 4), (76, true, 20), (78, true, 4), (80, true, 4), (82, true, 2), (83, true, 9), (84, true, 2), (86, true, 2), (88, true, 9), (89, true, 1), (90, true, 9), (91, true, 3), (92, true, 20), (93, true, 16), (95, true, 4), (97, true, 11), (98, true, 11), (102, true, 6), (103, true, 20), (104, true, 32), (105, true, 32), (106, true, 32), (107, true, 32), (108, true, 36), (109, true, 36), (110, true, 12), (113, true, 22), (114, true, 9), (115, true, 4), (116, true, 4), (117, true, 11), (118, true, 2), (119, true, 9), (120, true, 2), (121, true, 9), (122, true, 2), (123, true, 2), (124, true, 9), (125, true, 13), (126, true, 20), (127, true, 4), (128, true, 11), (129, true, 11), (130, true, 11), (131, true, 11), (132, true, 9), (133, true, 4), (134, true, 11), (136, true, 12), (137, false, 62), (138, true, 16), (139, true, 32), (140, true, 16), (141, false, 48)])
    (bcert := [(1132, false, 11), (1133, false, 11), (1134, false, 11), (1156, false, 11), (1157, false, 11), (1158, false, 11), (1160, false, 11), (1161, false, 11), (1196, false, 11), (1197, false, 7), (1260, false, 11), (1261, false, 2), (1262, false, 11), (1284, false, 11), (1285, false, 2), (1286, false, 11), (1288, false, 2), (1289, false, 2), (1388, false, 11), (1390, false, 11), (1412, false, 11), (1414, false, 11), (1644, false, 11), (1645, false, 7), (1668, false, 11), (1669, false, 7), (1672, false, 7), (1673, false, 7), (1708, false, 11), (1709, false, 7), (1772, false, 2), (1796, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse11)
    (cert := [(0, true, 20), (1, true, 2), (2, true, 11), (4, true, 4), (5, true, 20), (6, true, 12), (8, true, 2), (9, true, 18), (10, true, 10), (11, true, 18), (12, true, 7), (13, true, 7), (14, true, 11), (15, true, 10), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 7), (21, true, 2), (25, true, 7), (26, true, 7), (27, true, 11), (28, true, 3), (30, true, 14), (32, true, 4), (33, true, 7), (34, true, 16), (35, true, 2), (36, true, 7), (37, true, 4), (38, true, 3), (39, true, 9), (40, true, 9), (41, true, 14), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 18), (48, true, 4), (49, true, 2), (50, true, 4), (51, true, 4), (52, true, 4), (53, true, 4), (56, true, 2), (57, true, 4), (58, true, 2), (59, true, 2), (60, true, 14), (62, true, 16), (63, true, 4), (66, true, 4), (68, true, 4), (70, true, 4), (72, true, 4), (74, true, 4), (75, true, 4), (77, true, 4), (79, true, 4), (81, true, 4), (85, true, 4), (87, true, 4), (89, true, 4), (93, true, 20), (94, true, 2), (96, true, 4), (99, true, 2), (100, true, 2), (101, true, 2), (102, true, 7), (103, true, 4), (104, true, 18), (105, true, 16), (106, true, 18), (107, true, 16), (108, true, 16), (109, true, 18), (110, true, 16), (111, true, 2), (112, true, 2), (135, true, 2), (136, true, 18), (138, true, 20), (139, true, 4), (140, true, 16), (141, true, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
