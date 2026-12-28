import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Sparse9
import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse9)
    (cert := [(0, true, 52), (1, true, 5), (2, true, 31), (3, true, 6), (5, true, 6), (6, true, 52), (7, true, 26), (8, true, 52), (9, true, 6), (10, true, 52), (11, true, 23), (12, true, 26), (13, true, 31), (14, true, 26), (15, true, 8), (16, true, 8), (17, true, 24), (18, true, 8), (19, true, 26), (20, true, 8), (21, true, 24), (22, true, 6), (23, true, 6), (24, true, 1), (25, true, 15), (26, true, 1), (27, true, 52), (28, true, 20), (30, true, 8), (31, true, 43), (32, true, 8), (33, true, 24), (34, true, 1), (35, true, 7), (36, true, 8), (37, true, 72), (38, true, 98), (39, true, 46), (40, true, 13), (41, true, 16), (42, true, 26), (43, true, 13), (44, true, 26), (45, true, 6), (46, true, 13), (47, true, 13), (48, true, 26), (49, true, 26), (50, true, 13), (51, true, 13), (52, true, 8), (53, true, 52), (54, true, 52), (55, true, 36), (56, true, 52), (57, true, 52), (58, true, 98), (59, true, 52), (60, true, 26), (61, true, 33), (62, true, 13), (63, true, 13), (64, true, 13), (65, true, 6), (66, true, 13), (67, true, 13), (68, true, 26), (69, true, 13), (70, true, 13), (71, true, 20), (72, true, 13), (73, true, 13), (74, true, 13), (76, true, 10), (77, true, 72), (78, false, 98), (79, true, 26), (80, true, 52), (81, false, 43), (82, false, 46), (83, false, 20)])
    (bcert := [(1132, false, 13), (1133, false, 13), (1134, false, 13), (1156, false, 20), (1157, false, 20), (1158, false, 20), (1160, false, 20), (1161, false, 20), (1196, false, 13), (1197, false, 13), (1260, false, 13), (1262, false, 13), (1284, false, 20), (1285, false, 7), (1286, false, 20), (1288, false, 7), (1289, false, 7), (1388, false, 13), (1390, false, 13), (1412, false, 20), (1414, false, 20), (1416, false, 7), (1644, false, 13), (1645, false, 13), (1668, false, 20), (1669, false, 20), (1670, false, 7), (1672, false, 20), (1673, false, 20), (1708, false, 13), (1709, false, 13), (1796, false, 7), (1797, false, 7), (1800, false, 7), (1801, false, 7), (1924, false, 7), (1926, false, 7), (1928, false, 7)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse9)
    (cert := [(0, true, 20), (1, true, 1), (2, true, 12), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 20), (8, true, 20), (9, true, 2), (10, true, 20), (11, true, 10), (12, true, 10), (13, true, 12), (14, true, 10), (15, true, 3), (16, true, 3), (17, true, 9), (18, true, 3), (19, true, 10), (20, true, 3), (21, true, 9), (22, true, 2), (23, true, 2), (24, true, 1), (25, true, 5), (26, true, 1), (27, true, 20), (29, true, 10), (30, true, 3), (31, true, 18), (32, true, 3), (33, true, 9), (34, true, 1), (35, true, 3), (36, true, 2), (37, true, 28), (38, true, 38), (39, true, 18), (40, true, 5), (41, true, 6), (42, true, 10), (43, true, 5), (44, true, 10), (45, true, 2), (46, true, 5), (47, true, 5), (48, true, 10), (49, true, 10), (50, true, 5), (51, true, 5), (52, true, 3), (53, true, 20), (54, true, 20), (55, true, 14), (56, true, 20), (57, true, 20), (58, true, 38), (59, true, 20), (60, true, 10), (61, true, 13), (62, true, 5), (63, true, 5), (64, true, 5), (65, true, 2), (66, true, 5), (67, true, 5), (68, true, 10), (69, true, 5), (70, true, 5), (71, true, 8), (72, true, 5), (73, true, 5), (74, true, 5), (75, true, 4), (77, true, 28), (78, false, 38), (79, true, 10), (80, true, 20), (81, false, 18), (82, false, 18), (83, true, 10)])
    (bcert := [(1132, false, 5), (1133, false, 5), (1134, false, 5), (1156, false, 8), (1157, false, 8), (1158, false, 8), (1160, false, 8), (1161, false, 8), (1196, false, 5), (1197, false, 5), (1260, false, 5), (1262, false, 5), (1284, false, 8), (1285, false, 3), (1286, false, 8), (1288, false, 3), (1289, false, 3), (1388, false, 5), (1390, false, 5), (1412, false, 8), (1414, false, 8), (1416, false, 3), (1644, false, 5), (1645, false, 5), (1668, false, 8), (1669, false, 8), (1670, false, 3), (1672, false, 8), (1673, false, 8), (1708, false, 5), (1709, false, 5), (1796, false, 3), (1797, false, 3), (1800, false, 3), (1801, false, 3), (1924, false, 3), (1926, false, 3), (1928, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
