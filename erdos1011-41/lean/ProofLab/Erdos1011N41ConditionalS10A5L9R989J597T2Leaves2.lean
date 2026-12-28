import ProofLab.Erdos1011N41ConditionalS10A5L9R989J597T2Sparse2
import ProofLab.Erdos1011N41ConditionalS10A5L9R989J597T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R989J597t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse2)
    (cert := [(0, true, 32), (1, true, 4), (2, true, 2), (3, true, 20), (4, true, 32), (5, true, 16), (6, true, 20), (8, true, 32), (9, true, 16), (10, true, 20), (11, true, 16), (12, true, 19), (14, true, 8), (15, true, 8), (16, true, 24), (17, true, 8), (18, true, 8), (19, true, 8), (20, true, 4), (21, true, 20), (22, true, 8), (23, true, 3), (24, true, 16), (25, true, 8), (27, true, 4), (28, true, 8), (30, true, 12), (31, true, 12), (32, true, 7), (33, true, 16), (34, true, 4), (35, true, 8), (37, true, 4), (39, true, 4), (40, true, 3), (41, true, 16), (42, true, 19), (44, true, 1), (45, true, 16), (47, true, 38), (48, true, 2), (49, true, 1), (50, true, 3), (51, true, 3), (52, true, 5), (53, true, 8), (54, true, 3), (55, true, 3), (56, true, 3), (57, true, 3), (58, true, 2), (60, true, 4), (61, true, 2), (62, true, 2), (63, true, 3), (65, true, 5), (66, true, 4), (67, true, 8), (68, true, 4), (70, true, 4), (71, true, 4), (72, true, 2), (73, true, 7), (74, true, 7), (76, true, 4), (77, true, 9), (79, true, 4), (80, true, 8), (82, true, 4), (84, true, 4), (85, true, 8), (86, true, 30), (87, true, 32), (88, true, 29), (89, true, 16), (90, true, 29), (91, true, 29), (92, true, 29), (93, true, 16), (94, true, 4), (95, true, 13), (96, true, 3), (97, true, 3), (99, true, 1), (100, true, 2), (101, true, 4), (102, true, 2), (103, true, 2), (104, true, 3), (105, true, 5), (107, true, 5), (108, true, 3), (110, true, 5), (112, true, 5), (113, true, 8), (114, true, 4), (115, true, 4), (116, true, 1), (117, true, 3), (119, false, 3), (121, false, 38), (122, true, 8), (123, true, 35)])
    (bcert := [(1126, false, 8), (1134, false, 8), (1142, false, 8), (1156, false, 5), (1157, false, 5), (1160, false, 5), (1161, false, 5), (1164, false, 5), (1165, false, 1), (1190, false, 8), (1198, false, 4), (1206, false, 8), (1254, false, 8), (1262, false, 8), (1270, false, 4), (1284, false, 5), (1285, false, 1), (1288, false, 1), (1289, false, 1), (1292, false, 5), (1382, false, 8), (1390, false, 8), (1412, false, 5), (1420, false, 5), (1638, false, 8), (1646, false, 7), (1654, false, 5), (1668, false, 5), (1669, false, 2), (1672, false, 2), (1673, false, 2), (1676, false, 4), (1677, false, 1), (1702, false, 5), (1710, false, 4), (1718, false, 5), (1766, false, 4), (1774, false, 3), (1782, false, 1), (1796, false, 1), (1894, false, 3), (1902, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R989J597t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse2)
    (cert := [(0, true, 24), (3, true, 7), (4, true, 24), (6, true, 7), (7, true, 14), (8, true, 24), (10, true, 7), (13, true, 10), (14, true, 5), (15, true, 5), (16, true, 15), (17, true, 5), (19, true, 5), (20, true, 8), (21, true, 7), (24, true, 10), (25, true, 5), (26, true, 168), (28, true, 5), (29, true, 1), (30, true, 7), (31, true, 7), (33, true, 10), (36, true, 24), (38, true, 12), (40, true, 48), (43, true, 12), (46, true, 10), (59, true, 12), (64, true, 12), (67, true, 24), (69, true, 12), (72, true, 12), (75, true, 12), (78, true, 24), (81, true, 24), (83, true, 12), (85, true, 5), (86, true, 24), (87, true, 24), (88, true, 24), (89, true, 24), (90, true, 24), (91, true, 14), (92, true, 24), (95, true, 24), (98, true, 12), (99, true, 12), (101, true, 12), (105, true, 12), (106, true, 12), (107, true, 12), (109, true, 12), (110, true, 24), (111, true, 12), (112, true, 12), (113, true, 12), (114, true, 12), (118, true, 12), (119, false, 48), (122, false, 168)])
    (bcert := [(1126, false, 12), (1134, false, 12), (1142, false, 12), (1156, false, 12), (1157, false, 12), (1160, false, 12), (1161, false, 12), (1164, false, 12), (1190, false, 12), (1206, false, 12), (1254, false, 12), (1262, false, 12), (1284, false, 12), (1292, false, 12), (1382, false, 12), (1390, false, 12), (1412, false, 12), (1420, false, 12), (1638, false, 12), (1654, false, 12), (1668, false, 12), (1669, false, 12), (1672, false, 12), (1673, false, 12), (1702, false, 12), (1718, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
