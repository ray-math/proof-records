import ProofLab.Erdos1011N41ConditionalS10A5L9R989J597T2Sparse0
import ProofLab.Erdos1011N41ConditionalS10A5L9R989J597T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R989J597t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse0)
    (cert := [(0, true, 60), (2, true, 14), (7, true, 60), (9, true, 150), (10, true, 60), (12, true, 150), (15, true, 18), (16, true, 16), (17, true, 16), (18, true, 34), (20, true, 16), (22, true, 60), (23, true, 14), (24, true, 16), (25, true, 20), (26, true, 14), (27, true, 136), (29, true, 30), (31, true, 32), (32, true, 16), (33, true, 14), (34, true, 16), (35, true, 6), (36, true, 14), (37, true, 14), (39, true, 14), (40, true, 32), (43, true, 180), (44, true, 210), (46, true, 30), (49, true, 18), (50, true, 60), (51, true, 60), (52, true, 30), (53, true, 30), (54, true, 30), (55, true, 30), (56, true, 60), (59, true, 30), (62, true, 30), (64, true, 7), (65, true, 2), (66, true, 60), (67, true, 60), (68, true, 60), (69, true, 60), (70, true, 60), (71, true, 60), (72, true, 42), (74, true, 60), (75, true, 30), (78, true, 30), (79, true, 30), (80, true, 30), (81, true, 30), (82, true, 30), (83, true, 60), (85, true, 30), (88, true, 30), (89, true, 30), (90, true, 30), (92, true, 30), (95, true, 30), (96, false, 180), (97, false, 210), (98, false, 150)])
    (bcert := [(1126, false, 30), (1134, false, 30), (1142, false, 30), (1156, false, 30), (1157, false, 30), (1160, false, 30), (1161, false, 30), (1164, false, 30), (1190, false, 30), (1206, false, 30), (1254, false, 30), (1262, false, 30), (1284, false, 30), (1292, false, 30), (1382, false, 30), (1390, false, 30), (1412, false, 30), (1420, false, 30), (1638, false, 30), (1654, false, 30), (1668, false, 30), (1669, false, 30), (1672, false, 30), (1673, false, 30), (1702, false, 30), (1718, false, 30)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R989J597t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse0)
    (cert := [(0, true, 64), (1, true, 13), (2, true, 53), (3, true, 7), (4, true, 13), (5, true, 1), (6, true, 13), (7, true, 64), (8, true, 13), (9, true, 44), (10, true, 51), (11, true, 13), (12, true, 57), (13, true, 26), (14, true, 13), (15, true, 1), (16, true, 7), (17, true, 7), (18, true, 21), (19, true, 13), (20, true, 7), (21, true, 13), (24, true, 7), (26, true, 21), (28, true, 51), (30, true, 14), (32, true, 7), (34, true, 7), (36, true, 15), (37, true, 6), (38, true, 6), (40, true, 14), (41, true, 13), (42, true, 12), (43, true, 83), (44, true, 172), (45, true, 9), (46, true, 13), (47, true, 13), (48, true, 13), (49, true, 14), (50, true, 13), (51, true, 13), (53, true, 9), (56, true, 13), (57, true, 38), (58, true, 6), (59, true, 51), (60, true, 6), (61, true, 6), (62, true, 51), (63, true, 38), (65, true, 7), (66, true, 64), (67, true, 51), (68, true, 64), (69, true, 51), (70, true, 64), (71, true, 64), (72, true, 37), (73, true, 13), (74, true, 87), (76, true, 6), (77, true, 9), (78, true, 13), (80, true, 9), (83, true, 13), (84, true, 6), (85, true, 51), (86, true, 6), (87, true, 6), (88, true, 51), (89, true, 45), (90, true, 42), (91, true, 25), (93, true, 13), (94, true, 9), (95, true, 4), (96, false, 83), (97, false, 172), (98, true, 51)])
    (bcert := [(1126, false, 42), (1134, false, 42), (1142, false, 42), (1156, false, 45), (1157, false, 45), (1160, false, 45), (1161, false, 45), (1164, false, 45), (1165, false, 32), (1190, false, 42), (1198, false, 38), (1206, false, 29), (1254, false, 42), (1262, false, 42), (1270, false, 33), (1284, false, 45), (1285, false, 45), (1288, false, 45), (1289, false, 45), (1292, false, 45), (1293, false, 32), (1382, false, 42), (1390, false, 42), (1412, false, 45), (1420, false, 45), (1446, false, 13), (1454, false, 13), (1638, false, 42), (1646, false, 38), (1654, false, 42), (1668, false, 45), (1669, false, 45), (1672, false, 45), (1673, false, 45), (1676, false, 32), (1677, false, 32), (1702, false, 29), (1710, false, 25), (1718, false, 29), (1766, false, 33), (1774, false, 29), (1782, false, 33), (1796, false, 45), (1797, false, 45), (1800, false, 45), (1801, false, 45), (1804, false, 32), (1805, false, 32)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
