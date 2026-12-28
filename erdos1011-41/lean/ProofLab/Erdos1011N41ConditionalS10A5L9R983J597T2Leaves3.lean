import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Sparse3
import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse3)
    (cert := [(0, true, 36), (1, true, 4), (2, true, 27), (3, true, 8), (4, true, 8), (6, true, 34), (10, true, 34), (11, true, 2), (12, true, 8), (13, true, 34), (14, true, 11), (15, true, 14), (16, true, 21), (17, true, 12), (18, true, 5), (19, true, 5), (20, true, 15), (21, true, 2), (22, true, 5), (23, true, 12), (25, true, 5), (26, true, 2), (27, true, 13), (28, true, 8), (29, true, 2), (30, true, 10), (31, true, 26), (33, true, 12), (34, true, 5), (35, true, 79), (38, true, 10), (39, true, 2), (40, true, 5), (41, true, 15), (43, true, 4), (44, true, 6), (45, true, 10), (46, true, 2), (48, true, 12), (49, true, 2), (50, true, 76), (51, true, 2), (52, true, 4), (55, true, 2), (56, true, 10), (57, true, 12), (58, true, 14), (60, true, 14), (62, true, 8), (63, true, 2), (64, true, 6), (65, true, 4), (66, true, 14), (67, true, 10), (68, true, 2), (70, true, 12), (71, true, 2), (72, true, 6), (73, true, 8), (74, true, 14), (76, true, 10), (77, true, 2), (79, true, 12), (80, true, 2), (81, true, 5), (82, true, 34), (83, true, 26), (84, true, 36), (85, true, 36), (86, true, 36), (87, true, 34), (88, true, 36), (89, true, 12), (90, true, 28), (91, true, 10), (92, true, 4), (95, true, 10), (96, true, 10), (97, true, 14), (98, true, 14), (99, true, 14), (100, true, 14), (101, true, 14), (102, true, 10), (103, true, 8), (105, true, 2), (106, true, 4), (108, true, 2), (109, false, 76), (110, true, 12), (111, true, 26), (112, false, 79), (113, true, 12)])
    (bcert := [(1132, false, 14), (1133, false, 14), (1134, false, 14), (1156, false, 14), (1157, false, 14), (1158, false, 14), (1160, false, 14), (1161, false, 14), (1196, false, 14), (1197, false, 14), (1198, false, 10), (1260, false, 14), (1261, false, 4), (1262, false, 14), (1284, false, 14), (1285, false, 4), (1286, false, 14), (1288, false, 4), (1289, false, 4), (1388, false, 14), (1390, false, 14), (1412, false, 14), (1414, false, 14), (1644, false, 14), (1645, false, 14), (1646, false, 10), (1668, false, 14), (1669, false, 14), (1670, false, 10), (1672, false, 14), (1673, false, 14), (1708, false, 14), (1709, false, 14), (1710, false, 10), (1772, false, 4), (1773, false, 4), (1796, false, 4), (1797, false, 4), (1800, false, 4), (1801, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse3)
    (cert := [(0, true, 252), (2, true, 139), (3, true, 34), (5, true, 20), (6, true, 252), (7, true, 22), (8, true, 91), (9, true, 84), (10, true, 202), (12, true, 56), (13, true, 246), (16, true, 133), (17, true, 90), (18, true, 35), (19, true, 35), (20, true, 105), (21, true, 6), (22, true, 35), (23, true, 78), (24, true, 84), (25, true, 35), (26, true, 28), (27, true, 77), (28, true, 56), (29, true, 28), (30, true, 70), (31, true, 246), (32, true, 119), (34, true, 35), (36, true, 84), (37, true, 6), (40, true, 35), (41, true, 42), (42, true, 63), (44, true, 70), (47, true, 6), (50, true, 760), (52, true, 78), (53, true, 6), (54, true, 6), (56, true, 70), (57, true, 84), (58, true, 162), (59, true, 78), (60, true, 162), (61, true, 78), (62, true, 56), (63, true, 28), (64, true, 28), (65, true, 56), (66, true, 162), (67, true, 6), (69, true, 6), (72, true, 28), (73, true, 56), (74, true, 84), (75, true, 6), (78, true, 6), (81, true, 35), (82, true, 252), (83, true, 176), (84, true, 252), (85, true, 246), (86, true, 252), (87, true, 252), (88, true, 246), (89, true, 84), (90, true, 168), (91, true, 84), (92, true, 78), (93, true, 78), (94, true, 78), (95, true, 84), (96, true, 84), (97, true, 162), (98, true, 84), (99, true, 84), (100, true, 84), (101, true, 84), (103, true, 84), (104, true, 6), (106, true, 78), (107, true, 14), (109, false, 760), (110, true, 84), (111, true, 246), (112, true, 84), (113, false, 119)])
    (bcert := [(1132, false, 84), (1133, false, 84), (1134, false, 84), (1156, false, 84), (1157, false, 84), (1158, false, 84), (1160, false, 84), (1161, false, 84), (1196, false, 84), (1197, false, 78), (1198, false, 6), (1260, false, 84), (1262, false, 84), (1284, false, 84), (1286, false, 84), (1388, false, 84), (1390, false, 84), (1412, false, 84), (1414, false, 84), (1452, false, 6), (1454, false, 6), (1644, false, 84), (1645, false, 84), (1646, false, 6), (1668, false, 84), (1669, false, 84), (1670, false, 6), (1672, false, 84), (1673, false, 84), (1708, false, 78), (1709, false, 78)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
