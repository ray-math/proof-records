import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Sparse2
import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse2)
    (cert := [(0, true, 10), (4, true, 6), (5, true, 10), (8, true, 7), (10, true, 10), (13, true, 3), (15, true, 4), (16, true, 2), (17, true, 2), (18, true, 3), (19, true, 3), (21, true, 2), (23, true, 2), (24, true, 3), (25, true, 3), (27, true, 4), (28, true, 105), (31, true, 2), (33, true, 10), (36, true, 2), (37, true, 3), (38, true, 3), (39, true, 4), (42, true, 10), (43, true, 5), (45, true, 10), (53, true, 4), (62, true, 10), (64, true, 5), (66, true, 10), (69, true, 5), (72, true, 5), (74, true, 10), (76, true, 5), (78, true, 10), (81, true, 2), (82, true, 10), (83, true, 10), (84, true, 6), (85, true, 10), (86, true, 10), (87, true, 10), (88, true, 10), (90, true, 5), (92, true, 5), (99, true, 5), (100, true, 5), (102, true, 5), (103, true, 5), (106, true, 5), (109, true, 5), (114, false, 105)])
    (bcert := [(1132, false, 5), (1133, false, 5), (1134, false, 5), (1156, false, 5), (1157, false, 5), (1158, false, 5), (1160, false, 5), (1161, false, 5), (1164, false, 5), (1165, false, 5), (1166, false, 5), (1196, false, 5), (1197, false, 5), (1260, false, 5), (1262, false, 5), (1284, false, 5), (1286, false, 5), (1292, false, 5), (1294, false, 5), (1388, false, 5), (1390, false, 5), (1412, false, 5), (1414, false, 5), (1420, false, 5), (1422, false, 5), (1644, false, 5), (1645, false, 5), (1668, false, 5), (1669, false, 5), (1672, false, 5), (1673, false, 5), (1676, false, 5), (1677, false, 5), (1708, false, 5), (1709, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse2)
    (cert := [(0, true, 36), (1, true, 8), (2, true, 21), (3, true, 6), (5, true, 30), (6, true, 2), (7, true, 12), (8, true, 34), (9, true, 8), (10, true, 30), (11, true, 5), (12, true, 18), (13, true, 23), (14, true, 12), (16, true, 5), (17, true, 5), (19, true, 15), (20, true, 6), (21, true, 5), (22, true, 12), (23, true, 5), (25, true, 15), (26, true, 8), (27, true, 10), (29, true, 30), (30, true, 4), (31, true, 5), (32, true, 99), (34, true, 6), (35, true, 6), (36, true, 5), (37, true, 15), (40, true, 10), (41, true, 6), (44, true, 6), (46, true, 12), (47, true, 6), (48, true, 100), (49, true, 6), (50, true, 10), (51, true, 6), (52, true, 10), (54, true, 12), (55, true, 18), (56, true, 2), (57, true, 18), (58, true, 2), (59, true, 8), (60, true, 8), (61, true, 18), (63, true, 6), (65, true, 6), (67, true, 12), (68, true, 6), (70, true, 8), (71, true, 8), (73, true, 16), (75, true, 6), (77, true, 6), (79, true, 12), (80, true, 6), (81, true, 5), (82, true, 30), (83, true, 26), (84, true, 36), (85, true, 36), (86, true, 36), (87, true, 30), (88, true, 36), (89, true, 12), (90, true, 32), (91, true, 8), (93, true, 10), (94, true, 2), (95, true, 2), (96, true, 8), (97, true, 8), (98, true, 18), (101, true, 16), (102, true, 16), (104, true, 16), (105, true, 16), (106, true, 6), (107, true, 2), (108, true, 6), (110, true, 10), (111, true, 2), (112, false, 100), (113, true, 12), (114, true, 30), (115, false, 99), (116, false, 4)])
    (bcert := [(1132, false, 16), (1133, false, 16), (1134, false, 16), (1156, false, 16), (1157, false, 16), (1158, false, 16), (1160, false, 16), (1161, false, 16), (1196, false, 16), (1197, false, 16), (1198, false, 6), (1260, false, 16), (1261, false, 8), (1262, false, 16), (1284, false, 16), (1285, false, 8), (1286, false, 16), (1288, false, 8), (1289, false, 8), (1388, false, 16), (1390, false, 16), (1412, false, 16), (1414, false, 16), (1644, false, 16), (1645, false, 16), (1646, false, 6), (1668, false, 16), (1669, false, 16), (1670, false, 6), (1672, false, 16), (1673, false, 16), (1708, false, 16), (1709, false, 16), (1710, false, 6), (1772, false, 8), (1773, false, 8), (1796, false, 8), (1797, false, 8), (1800, false, 8), (1801, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
