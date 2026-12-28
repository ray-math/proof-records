import ProofLab.Erdos1011N41ConditionalS10A5L9R989J597T2Sparse7
import ProofLab.Erdos1011N41ConditionalS10A5L9R989J597T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R989J597t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse7)
    (cert := [(0, true, 14), (2, true, 2), (7, true, 4), (9, true, 4), (10, true, 4), (11, true, 1), (12, true, 3), (13, true, 14), (15, true, 4), (16, true, 7), (17, true, 2), (18, true, 14), (19, true, 4), (20, true, 9), (21, true, 4), (22, true, 4), (23, true, 2), (24, true, 2), (25, true, 3), (26, true, 3), (28, true, 2), (29, true, 4), (30, true, 4), (31, true, 2), (33, true, 6), (34, true, 1), (35, true, 4), (36, true, 2), (37, true, 12), (38, true, 2), (40, true, 1), (41, true, 5), (42, true, 4), (44, true, 2), (45, true, 4), (46, true, 29), (48, true, 2), (52, true, 4), (53, true, 8), (56, true, 8), (57, true, 1), (59, true, 1), (60, true, 1), (61, true, 5), (64, true, 2), (66, true, 4), (67, true, 4), (70, true, 2), (71, true, 2), (72, true, 14), (73, true, 14), (74, true, 14), (75, true, 14), (76, true, 14), (77, true, 14), (78, true, 10), (79, true, 4), (80, true, 11), (81, true, 1), (82, true, 2), (83, true, 1), (85, true, 1), (86, true, 1), (87, true, 5), (88, true, 4), (89, true, 4), (90, true, 4), (91, true, 4), (92, true, 2), (93, true, 3), (95, true, 5), (96, true, 4), (97, false, 29), (98, true, 12)])
    (bcert := [(1126, false, 7), (1134, false, 7), (1142, false, 7), (1156, false, 7), (1157, false, 7), (1158, false, 3), (1160, false, 7), (1161, false, 7), (1164, false, 7), (1165, false, 2), (1166, false, 3), (1190, false, 7), (1198, false, 2), (1206, false, 7), (1254, false, 7), (1262, false, 7), (1270, false, 4), (1284, false, 7), (1285, false, 4), (1286, false, 3), (1288, false, 4), (1289, false, 4), (1292, false, 7), (1294, false, 3), (1382, false, 7), (1390, false, 7), (1412, false, 7), (1414, false, 3), (1420, false, 7), (1422, false, 3), (1638, false, 7), (1646, false, 2), (1654, false, 7), (1668, false, 7), (1669, false, 7), (1670, false, 3), (1672, false, 7), (1673, false, 7), (1676, false, 2), (1677, false, 2), (1702, false, 7), (1710, false, 2), (1718, false, 7), (1766, false, 4), (1782, false, 4), (1796, false, 4), (1797, false, 4), (1800, false, 4), (1801, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R989J597t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse7)
    (cert := [(0, true, 3), (1, true, 5), (3, true, 5), (4, true, 4), (5, true, 2), (6, true, 6), (8, true, 1), (12, true, 1), (13, true, 8), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 2), (18, true, 7), (19, true, 6), (20, true, 5), (21, true, 8), (22, true, 5), (23, true, 3), (24, true, 3), (25, true, 6), (26, true, 3), (27, true, 2), (28, true, 3), (29, true, 1), (31, true, 3), (32, true, 5), (33, true, 4), (35, true, 6), (36, true, 3), (38, true, 3), (39, true, 1), (40, true, 4), (41, true, 4), (43, true, 6), (45, true, 6), (47, true, 6), (49, true, 2), (50, true, 2), (51, true, 6), (54, true, 1), (55, true, 1), (58, true, 1), (62, true, 1), (63, true, 1), (65, true, 1), (66, true, 2), (68, true, 2), (69, true, 2), (71, true, 3), (74, true, 9), (75, true, 1), (76, true, 9), (77, true, 9), (78, true, 7), (80, true, 4), (84, true, 1), (87, true, 1), (88, true, 2), (89, true, 2), (90, true, 2), (91, true, 2), (93, true, 1), (94, true, 2), (96, true, 6), (97, true, 6)])
    (bcert := [(1126, false, 2), (1134, false, 2), (1142, false, 2), (1156, false, 2), (1157, false, 2), (1160, false, 2), (1161, false, 2), (1164, false, 2), (1165, false, 2), (1190, false, 2), (1198, false, 2), (1254, false, 2), (1262, false, 2), (1270, false, 1), (1284, false, 2), (1285, false, 1), (1288, false, 1), (1289, false, 1), (1292, false, 2), (1293, false, 1), (1382, false, 2), (1390, false, 2), (1412, false, 2), (1420, false, 2), (1446, false, 2), (1454, false, 2), (1638, false, 2), (1646, false, 2), (1654, false, 2), (1668, false, 2), (1669, false, 2), (1672, false, 2), (1673, false, 2), (1676, false, 2), (1677, false, 2), (1766, false, 1), (1774, false, 1), (1782, false, 1), (1796, false, 1), (1797, false, 1), (1800, false, 1), (1801, false, 1), (1804, false, 1), (1805, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
