import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Sparse0
import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse0)
    (cert := [(0, true, 6), (1, true, 3), (3, true, 4), (5, true, 6), (7, true, 5), (10, true, 6), (13, true, 3), (15, true, 2), (16, true, 2), (17, true, 1), (18, true, 1), (19, true, 3), (21, true, 1), (23, true, 1), (24, true, 3), (29, true, 2), (31, true, 52), (34, true, 1), (36, true, 6), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (43, true, 2), (45, true, 6), (46, true, 2), (47, true, 6), (49, true, 6), (50, true, 2), (52, true, 2), (53, true, 2), (55, true, 2), (56, true, 20), (57, true, 2), (59, true, 2), (60, true, 2), (62, true, 2), (63, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (72, true, 2), (74, true, 4), (76, true, 6), (80, true, 2), (82, true, 6), (84, true, 2), (85, true, 6), (87, true, 1), (88, true, 6), (89, true, 6), (90, true, 2), (91, true, 6), (92, true, 4), (93, true, 4), (94, true, 4), (96, true, 6), (98, true, 2), (105, true, 2), (108, true, 2), (109, true, 2), (110, true, 2), (111, true, 2), (112, true, 2), (113, true, 2), (116, true, 2), (118, false, 6), (119, false, 20), (120, false, 52)])
    (bcert := [(1132, false, 4), (1133, false, 4), (1134, false, 4), (1156, false, 4), (1157, false, 4), (1158, false, 4), (1160, false, 4), (1161, false, 4), (1164, false, 2), (1165, false, 2), (1166, false, 2), (1196, false, 4), (1197, false, 4), (1198, false, 2), (1260, false, 4), (1261, false, 2), (1262, false, 4), (1284, false, 4), (1285, false, 2), (1286, false, 4), (1288, false, 2), (1289, false, 2), (1292, false, 2), (1294, false, 2), (1388, false, 4), (1390, false, 4), (1412, false, 4), (1414, false, 4), (1420, false, 2), (1422, false, 2), (1644, false, 4), (1645, false, 2), (1646, false, 2), (1668, false, 4), (1669, false, 2), (1670, false, 2), (1672, false, 2), (1673, false, 2), (1676, false, 2), (1708, false, 2), (1709, false, 2), (1772, false, 2), (1774, false, 2), (1796, false, 2), (1798, false, 2), (1900, false, 2), (1924, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse0)
    (cert := [(0, true, 60), (1, true, 53), (2, true, 8), (4, true, 40), (5, true, 60), (6, true, 20), (7, true, 60), (8, true, 12), (9, true, 8), (10, true, 56), (11, true, 33), (12, true, 20), (13, true, 33), (14, true, 24), (15, true, 24), (17, true, 7), (18, true, 7), (19, true, 21), (20, true, 4), (21, true, 7), (22, true, 20), (23, true, 7), (24, true, 21), (25, true, 4), (26, true, 8), (27, true, 8), (28, true, 10), (30, true, 4), (32, true, 40), (33, true, 12), (34, true, 7), (35, true, 137), (37, true, 20), (38, true, 7), (40, true, 21), (42, true, 14), (44, true, 16), (48, true, 20), (49, true, 152), (50, true, 4), (51, true, 4), (53, true, 4), (54, true, 14), (56, true, 144), (57, true, 4), (58, true, 20), (59, true, 4), (60, true, 4), (61, true, 4), (62, true, 4), (63, true, 4), (64, true, 24), (66, true, 4), (67, true, 4), (68, true, 4), (69, true, 4), (70, true, 4), (71, true, 20), (72, true, 24), (73, true, 20), (75, true, 16), (77, true, 20), (78, true, 8), (79, true, 8), (81, true, 16), (83, true, 16), (86, true, 20), (87, true, 7), (88, true, 60), (89, true, 42), (90, true, 56), (91, true, 56), (92, true, 56), (93, true, 56), (94, true, 60), (95, true, 20), (96, true, 40), (97, true, 20), (99, true, 4), (100, true, 4), (101, true, 4), (102, true, 4), (103, true, 4), (104, true, 20), (105, true, 24), (106, true, 20), (107, true, 16), (108, true, 16), (110, true, 20), (111, true, 20), (112, true, 16), (114, true, 20), (115, true, 4), (117, true, 6), (118, false, 152), (119, false, 144), (120, true, 40), (121, false, 137), (122, false, 12)])
    (bcert := [(1132, false, 20), (1133, false, 20), (1134, false, 20), (1156, false, 20), (1157, false, 20), (1158, false, 20), (1160, false, 20), (1161, false, 20), (1196, false, 20), (1197, false, 16), (1198, false, 20), (1260, false, 20), (1262, false, 20), (1284, false, 20), (1286, false, 20), (1388, false, 20), (1390, false, 20), (1412, false, 20), (1414, false, 20), (1452, false, 4), (1454, false, 4), (1644, false, 20), (1645, false, 16), (1646, false, 20), (1668, false, 20), (1669, false, 16), (1670, false, 20), (1672, false, 16), (1673, false, 16), (1708, false, 20), (1709, false, 16), (1710, false, 20), (1900, false, 4), (1902, false, 4), (1924, false, 4), (1926, false, 4), (1964, false, 4), (1966, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
