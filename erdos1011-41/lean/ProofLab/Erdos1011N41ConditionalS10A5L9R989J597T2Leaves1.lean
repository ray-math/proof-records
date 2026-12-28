import ProofLab.Erdos1011N41ConditionalS10A5L9R989J597T2Sparse1
import ProofLab.Erdos1011N41ConditionalS10A5L9R989J597T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R989J597t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse1)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 1), (7, true, 1), (8, true, 1), (11, true, 1), (12, true, 1), (13, true, 2), (14, true, 1), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 3), (19, true, 2), (20, true, 2), (21, true, 2), (23, true, 1), (24, true, 1), (26, true, 3), (28, true, 1), (30, true, 1), (32, true, 1), (33, true, 2), (34, true, 4), (37, true, 2), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 2), (45, true, 2), (51, true, 2), (68, true, 1), (69, true, 1), (72, true, 2), (73, true, 2), (76, true, 2), (92, true, 2), (94, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R989J597t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR989Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse1)
    (cert := [(0, true, 11), (6, true, 10), (9, true, 8), (10, true, 11), (14, true, 9), (16, true, 2), (18, true, 9), (20, true, 9), (21, true, 9), (22, true, 2), (23, true, 1), (24, true, 1), (25, true, 3), (27, true, 9), (28, true, 1), (29, true, 2), (30, true, 1), (31, true, 3), (35, true, 9), (36, true, 2), (38, true, 1), (39, true, 1), (40, true, 2), (41, true, 1), (43, true, 2), (44, true, 14), (45, true, 20), (46, true, 20), (47, true, 1), (48, true, 1), (49, true, 9), (50, true, 2), (52, true, 98), (53, true, 9), (54, true, 9), (55, true, 9), (56, true, 2), (57, true, 11), (58, true, 9), (59, true, 9), (60, true, 2), (61, true, 9), (62, true, 9), (63, true, 2), (64, true, 1), (65, true, 2), (66, true, 1), (67, true, 1), (68, true, 1), (69, true, 11), (70, true, 2), (71, true, 22), (73, true, 2), (74, true, 2), (75, true, 11), (77, true, 19), (78, true, 1), (79, true, 1), (80, true, 2), (81, true, 2), (82, true, 1), (83, true, 2), (84, true, 1), (85, true, 1), (86, true, 10), (87, true, 9), (88, true, 1), (89, true, 9), (90, true, 1), (91, false, 14), (92, true, 20), (93, false, 98), (94, true, 9), (95, false, 29)])
    (bcert := [(1126, false, 9), (1134, false, 9), (1142, false, 9), (1156, false, 10), (1157, false, 10), (1160, false, 10), (1161, false, 10), (1164, false, 10), (1165, false, 9), (1190, false, 9), (1198, false, 9), (1254, false, 9), (1262, false, 9), (1270, false, 7), (1284, false, 10), (1285, false, 9), (1288, false, 9), (1289, false, 9), (1292, false, 10), (1293, false, 8), (1382, false, 9), (1390, false, 9), (1412, false, 10), (1420, false, 10), (1446, false, 9), (1454, false, 9), (1638, false, 9), (1646, false, 9), (1668, false, 10), (1669, false, 1), (1672, false, 1), (1673, false, 1), (1676, false, 9), (1702, false, 9), (1710, false, 9), (1766, false, 7), (1774, false, 7), (1796, false, 9), (1804, false, 8), (1894, false, 9), (1902, false, 9), (1924, false, 9), (1932, false, 9), (1958, false, 9), (1966, false, 9)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R989J597t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
