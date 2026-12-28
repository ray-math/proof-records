import ProofLab.Erdos1011N41ConditionalS10A5L9R989J597T2Sparse4
import ProofLab.Erdos1011N41ConditionalS10A5L9R989J597T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R989J597t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse4)
    (cert := [(0, true, 52), (1, true, 16), (5, true, 43), (6, true, 6), (8, true, 16), (9, true, 7), (10, true, 80), (13, true, 43), (14, true, 46), (15, true, 76), (17, true, 24), (18, true, 49), (19, true, 100), (21, true, 14), (22, true, 14), (23, true, 42), (24, true, 4), (25, true, 14), (26, true, 6), (27, true, 14), (28, true, 42), (30, true, 28), (31, true, 14), (33, true, 32), (34, true, 102), (36, true, 2), (37, true, 14), (38, true, 35), (39, true, 7), (40, true, 8), (43, true, 28), (44, true, 64), (46, true, 15), (47, true, 2), (48, true, 109), (49, true, 38), (50, true, 2), (51, true, 2), (52, true, 17), (53, true, 2), (54, true, 4), (55, true, 28), (57, true, 32), (58, true, 8), (59, true, 8), (60, true, 8), (61, true, 8), (62, true, 8), (63, true, 8), (64, true, 8), (65, true, 8), (66, true, 2), (67, true, 17), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 17), (72, true, 40), (73, true, 11), (74, true, 2), (75, true, 23), (76, true, 8), (77, true, 17), (78, true, 33), (79, true, 7), (80, true, 40), (81, true, 2), (82, true, 15), (83, true, 2), (84, true, 14), (85, true, 80), (86, true, 76), (87, true, 72), (88, true, 76), (89, true, 72), (90, true, 72), (91, true, 72), (92, true, 32), (93, true, 52), (94, true, 2), (95, true, 8), (96, true, 15), (97, true, 2), (98, true, 2), (99, true, 17), (100, true, 2), (101, true, 17), (102, true, 2), (103, true, 2), (104, true, 2), (105, true, 17), (106, true, 11), (107, true, 2), (108, true, 23), (109, true, 8), (110, true, 17), (111, true, 40), (112, true, 17), (113, true, 2), (114, true, 23), (115, true, 29), (116, true, 21), (117, true, 2), (118, true, 2), (119, true, 6), (120, true, 17), (121, true, 4), (123, false, 109), (124, true, 38), (125, true, 32), (126, true, 102), (127, false, 102), (128, true, 32)])
    (bcert := [(1126, false, 29), (1134, false, 29), (1142, false, 29), (1156, false, 23), (1157, false, 23), (1160, false, 23), (1161, false, 23), (1164, false, 23), (1190, false, 29), (1198, false, 6), (1206, false, 25), (1254, false, 29), (1262, false, 29), (1270, false, 12), (1284, false, 23), (1285, false, 6), (1288, false, 6), (1289, false, 6), (1292, false, 23), (1382, false, 29), (1390, false, 29), (1412, false, 23), (1420, false, 23), (1446, false, 2), (1638, false, 29), (1646, false, 12), (1654, false, 21), (1668, false, 23), (1669, false, 15), (1672, false, 15), (1673, false, 15), (1676, false, 6), (1702, false, 21), (1710, false, 4), (1718, false, 19), (1766, false, 12), (1774, false, 12), (1782, false, 4), (1796, false, 6), (1804, false, 6), (1894, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R989J597t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(364, (1 : Int))], none, some (0 : Int)⟩, ⟨[(428, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse4)
    (cert := [(0, true, 3), (2, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (7, true, 1), (9, true, 1), (10, true, 3), (11, true, 1), (12, true, 3), (13, true, 2), (15, true, 3), (16, true, 1), (17, true, 3), (19, true, 3), (20, true, 1), (21, true, 1), (22, true, 1), (23, true, 3), (25, true, 1), (27, true, 1), (28, true, 1), (29, true, 2), (30, true, 2), (31, true, 1), (32, true, 2), (34, true, 2), (35, true, 2), (37, true, 1), (38, true, 1), (39, true, 2), (41, true, 1), (42, true, 1), (45, true, 3), (49, true, 3), (56, true, 2), (57, true, 2), (84, true, 1), (85, true, 2), (86, true, 3), (87, true, 2), (88, true, 2), (89, true, 3), (91, true, 3), (92, true, 3), (122, true, 1), (124, true, 3), (125, true, 2), (126, true, 2), (127, true, 3), (128, false, 2), (129, false, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
