import ProofLab.Erdos1011N41ConditionalS10A5L9R989J597T2Sparse3
import ProofLab.Erdos1011N41ConditionalS10A5L9R989J597T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R989J597t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse3)
    (cert := [(0, true, 24), (3, true, 13), (5, true, 17), (8, true, 24), (9, true, 12), (10, true, 13), (12, true, 22), (13, true, 24), (14, true, 17), (15, true, 12), (16, true, 13), (17, true, 50), (18, true, 3), (19, true, 3), (20, true, 9), (22, true, 3), (23, true, 3), (24, true, 9), (26, true, 4), (27, true, 2), (28, true, 3), (29, true, 37), (30, true, 50), (31, true, 45), (33, true, 3), (34, true, 9), (36, true, 6), (37, true, 38), (38, true, 4), (39, true, 28), (40, true, 16), (42, true, 4), (46, true, 6), (48, true, 16), (49, true, 4), (50, true, 4), (51, true, 4), (52, true, 8), (54, true, 4), (55, true, 4), (56, true, 4), (58, true, 8), (59, true, 4), (60, true, 4), (61, true, 12), (62, true, 4), (63, true, 4), (64, true, 4), (65, true, 3), (66, true, 18), (67, true, 24), (68, true, 20), (69, true, 24), (70, true, 20), (71, true, 20), (72, true, 20), (73, true, 12), (74, true, 16), (75, true, 4), (77, true, 4), (79, true, 4), (80, true, 4), (82, true, 4), (84, true, 8), (85, true, 4), (86, true, 8), (87, true, 8), (88, true, 4), (90, true, 4), (91, true, 4), (94, true, 6), (95, false, 28), (96, true, 16), (97, true, 16), (98, true, 50), (99, false, 50), (100, false, 37), (101, false, 45)])
    (bcert := [(1126, false, 8), (1134, false, 8), (1142, false, 8), (1156, false, 8), (1157, false, 8), (1160, false, 8), (1161, false, 8), (1164, false, 8), (1190, false, 8), (1206, false, 8), (1254, false, 8), (1262, false, 8), (1284, false, 8), (1292, false, 8), (1382, false, 8), (1390, false, 8), (1398, false, 4), (1412, false, 8), (1416, false, 4), (1420, false, 8), (1446, false, 4), (1462, false, 4), (1638, false, 8), (1646, false, 4), (1654, false, 4), (1668, false, 8), (1669, false, 4), (1672, false, 4), (1673, false, 4), (1676, false, 4), (1702, false, 4), (1718, false, 4), (1766, false, 4), (1774, false, 4), (1796, false, 4), (1804, false, 4), (1894, false, 4), (1924, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R989J597t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse3)
    (cert := [(0, true, 108), (1, true, 2), (2, true, 2), (3, true, 67), (4, true, 2), (5, true, 67), (6, true, 2), (7, true, 2), (8, true, 108), (9, true, 54), (10, true, 92), (11, true, 2), (12, true, 106), (13, true, 107), (16, true, 92), (17, true, 240), (18, true, 14), (19, true, 14), (20, true, 42), (21, true, 1), (22, true, 14), (23, true, 14), (24, true, 42), (25, true, 5), (26, true, 23), (28, true, 14), (29, true, 119), (30, true, 239), (32, true, 54), (33, true, 14), (35, true, 42), (36, true, 28), (37, true, 185), (38, true, 26), (39, true, 265), (40, true, 54), (41, true, 25), (42, true, 27), (43, true, 1), (44, true, 1), (45, true, 1), (47, true, 28), (48, true, 54), (49, true, 27), (50, true, 27), (52, true, 54), (53, true, 27), (56, true, 52), (57, true, 2), (58, true, 54), (61, true, 54), (62, true, 27), (65, true, 14), (66, true, 108), (67, true, 107), (68, true, 108), (69, true, 107), (70, true, 108), (71, true, 80), (72, true, 107), (73, true, 54), (74, true, 79), (75, true, 26), (76, true, 25), (77, true, 27), (78, true, 1), (79, true, 27), (80, true, 27), (81, true, 27), (82, true, 52), (83, true, 2), (84, true, 54), (85, true, 27), (86, true, 52), (87, true, 27), (88, true, 26), (89, true, 1), (90, true, 2), (92, true, 25), (93, true, 26), (95, false, 265), (96, true, 54), (97, true, 54), (98, true, 239), (99, false, 238), (100, false, 119), (101, true, 54)])
    (bcert := [(1126, false, 27), (1134, false, 27), (1142, false, 27), (1156, false, 52), (1157, false, 52), (1160, false, 52), (1161, false, 52), (1164, false, 52), (1165, false, 50), (1190, false, 27), (1206, false, 26), (1254, false, 27), (1262, false, 27), (1284, false, 52), (1285, false, 50), (1288, false, 50), (1289, false, 50), (1292, false, 52), (1293, false, 50), (1382, false, 27), (1390, false, 27), (1412, false, 52), (1420, false, 52), (1446, false, 1), (1638, false, 27), (1654, false, 27), (1668, false, 52), (1669, false, 52), (1672, false, 52), (1673, false, 52), (1676, false, 50), (1677, false, 50), (1702, false, 26), (1718, false, 26), (1796, false, 50), (1797, false, 50), (1800, false, 50), (1801, false, 50), (1804, false, 50), (1805, false, 50)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
