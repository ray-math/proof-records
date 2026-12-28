import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Sparse7
import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse7)
    (cert := [(0, true, 52), (1, true, 39), (2, true, 52), (3, true, 2), (6, true, 52), (7, true, 2), (8, true, 15), (9, true, 46), (10, true, 39), (11, true, 32), (12, true, 26), (13, true, 7), (14, true, 7), (15, true, 21), (16, true, 6), (17, true, 7), (18, true, 7), (19, true, 18), (20, true, 52), (21, true, 21), (22, true, 2), (23, true, 2), (24, true, 2), (26, true, 14), (27, true, 62), (29, true, 26), (30, true, 7), (31, true, 62), (32, true, 36), (35, true, 7), (36, true, 2), (38, true, 21), (39, true, 10), (40, true, 4), (41, true, 20), (42, true, 1), (43, true, 1), (44, true, 26), (45, true, 26), (46, true, 42), (47, true, 6), (48, true, 6), (49, true, 6), (50, true, 14), (51, true, 6), (52, true, 6), (53, true, 4), (54, true, 2), (55, true, 210), (56, true, 26), (57, true, 1), (58, true, 7), (59, true, 26), (60, true, 2), (61, true, 8), (62, true, 2), (63, true, 20), (64, true, 26), (65, true, 26), (66, true, 1), (67, true, 7), (68, true, 26), (69, true, 7), (70, true, 52), (71, true, 46), (72, true, 38), (73, true, 46), (74, true, 52), (75, true, 52), (76, true, 46), (77, true, 26), (78, true, 1), (79, true, 37), (80, true, 6), (81, true, 1), (82, true, 6), (83, true, 6), (84, true, 6), (85, true, 6), (86, true, 6), (87, true, 1), (88, true, 7), (89, true, 1), (90, true, 19), (91, true, 25), (92, true, 6), (93, true, 18), (94, true, 19), (95, true, 13), (96, true, 6), (97, true, 6), (98, true, 12), (100, true, 26), (101, false, 42), (102, false, 210), (103, true, 62), (104, true, 70), (105, false, 62), (106, true, 62), (107, true, 26)])
    (bcert := [(1132, false, 19), (1133, false, 19), (1134, false, 19), (1156, false, 18), (1157, false, 18), (1158, false, 18), (1160, false, 18), (1161, false, 18), (1196, false, 19), (1197, false, 13), (1198, false, 13), (1260, false, 19), (1261, false, 13), (1262, false, 19), (1284, false, 18), (1285, false, 12), (1286, false, 18), (1288, false, 12), (1289, false, 12), (1388, false, 19), (1390, false, 19), (1412, false, 18), (1414, false, 18), (1452, false, 6), (1644, false, 19), (1645, false, 19), (1646, false, 13), (1668, false, 18), (1669, false, 18), (1670, false, 12), (1672, false, 18), (1673, false, 18), (1708, false, 13), (1709, false, 13), (1710, false, 7), (1772, false, 13), (1773, false, 13), (1774, false, 13), (1796, false, 12), (1797, false, 12), (1798, false, 12), (1800, false, 12), (1801, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse7)
    (cert := [(0, true, 4), (1, true, 3), (2, true, 4), (4, true, 1), (5, true, 4), (6, true, 4), (9, true, 4), (10, true, 3), (11, true, 4), (12, true, 4), (13, true, 1), (14, true, 1), (15, true, 3), (17, true, 1), (18, true, 1), (20, true, 2), (21, true, 3), (25, true, 2), (27, true, 4), (28, true, 5), (30, true, 1), (33, true, 4), (34, true, 4), (35, true, 1), (37, true, 2), (38, true, 1), (40, true, 2), (45, true, 4), (50, true, 2), (55, true, 4), (69, true, 1), (70, true, 4), (71, true, 4), (72, true, 2), (73, true, 4), (74, true, 4), (75, true, 4), (76, true, 4), (77, true, 4), (99, true, 2), (100, true, 4), (102, false, 4), (103, true, 4), (104, true, 2), (105, true, 8), (106, false, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
