import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Sparse5
import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse5)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 2), (3, true, 1), (4, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 2), (15, true, 2), (17, true, 2), (18, true, 4), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 1), (23, true, 1), (24, true, 3), (26, true, 1), (27, true, 1), (28, true, 4), (31, true, 1), (32, true, 1), (33, true, 1), (37, true, 2), (41, true, 1), (43, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 2), (53, true, 2), (58, true, 2), (75, true, 1), (76, true, 1), (80, true, 2), (83, true, 2), (104, true, 2), (108, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse5)
    (cert := [(0, true, 44), (5, true, 32), (8, true, 44), (11, true, 22), (12, true, 44), (14, true, 2), (15, true, 43), (16, true, 14), (17, true, 22), (18, true, 32), (20, true, 23), (21, true, 22), (22, true, 6), (23, true, 6), (24, true, 18), (25, true, 1), (26, true, 6), (27, true, 6), (29, true, 14), (30, true, 44), (32, true, 18), (34, true, 2), (35, true, 2), (36, true, 2), (38, true, 12), (39, true, 22), (40, true, 28), (41, true, 6), (42, true, 78), (43, true, 6), (44, true, 2), (45, true, 8), (47, true, 10), (48, true, 8), (50, true, 12), (51, true, 21), (52, true, 22), (53, true, 22), (54, true, 21), (55, true, 6), (56, true, 1), (57, true, 1), (58, true, 12), (59, true, 6), (60, true, 6), (61, true, 4), (62, true, 2), (63, true, 161), (64, true, 22), (65, true, 1), (66, true, 22), (67, true, 10), (68, true, 16), (69, true, 10), (70, true, 16), (71, true, 22), (72, true, 22), (73, true, 1), (74, true, 22), (75, true, 6), (76, true, 44), (77, true, 43), (78, true, 32), (79, true, 43), (80, true, 44), (81, true, 44), (82, true, 43), (83, true, 22), (84, true, 27), (85, true, 6), (86, true, 10), (87, true, 6), (88, true, 6), (89, true, 6), (90, true, 6), (91, true, 1), (92, true, 10), (93, true, 16), (94, true, 10), (95, true, 16), (96, true, 22), (97, true, 1), (98, true, 6), (99, true, 21), (100, true, 15), (101, true, 1), (102, true, 6), (103, true, 10), (104, true, 22), (105, false, 21), (106, false, 161), (107, true, 22), (108, true, 58), (109, false, 22), (110, false, 78), (111, false, 28)])
    (bcert := [(1132, false, 21), (1133, false, 21), (1134, false, 21), (1156, false, 6), (1157, false, 6), (1158, false, 6), (1160, false, 6), (1161, false, 6), (1196, false, 21), (1197, false, 20), (1198, false, 15), (1260, false, 21), (1261, false, 15), (1262, false, 21), (1284, false, 6), (1286, false, 6), (1388, false, 21), (1390, false, 21), (1412, false, 6), (1414, false, 6), (1452, false, 6), (1644, false, 21), (1645, false, 21), (1646, false, 15), (1668, false, 6), (1669, false, 6), (1672, false, 6), (1673, false, 6), (1708, false, 20), (1709, false, 20), (1710, false, 14), (1772, false, 15), (1773, false, 15), (1774, false, 15), (1900, false, 5), (1964, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
