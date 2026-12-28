import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Sparse8
import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse8)
    (cert := [(0, true, 4), (1, true, 3), (5, true, 4), (6, true, 4), (7, true, 1), (8, true, 4), (10, true, 3), (11, true, 4), (12, true, 4), (14, true, 1), (15, true, 1), (17, true, 3), (20, true, 1), (24, true, 1), (25, true, 2), (26, true, 3), (31, true, 2), (33, true, 4), (34, true, 4), (35, true, 1), (36, true, 4), (38, true, 4), (39, true, 1), (41, true, 2), (42, true, 1), (44, true, 2), (49, true, 4), (50, true, 1), (55, true, 2), (65, true, 5), (82, true, 1), (83, true, 4), (84, true, 4), (85, true, 2), (86, true, 4), (87, true, 4), (88, true, 4), (89, true, 4), (90, true, 4), (111, true, 2), (112, true, 4), (113, false, 1), (114, false, 5), (115, true, 4), (116, true, 2), (117, true, 8), (118, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse8)
    (cert := [(0, true, 965), (1, true, 340), (2, true, 165), (3, true, 120), (4, true, 626), (5, true, 1010), (6, true, 1010), (8, true, 586), (9, true, 45), (10, true, 340), (11, true, 205), (13, true, 264), (14, true, 192), (15, true, 192), (16, true, 118), (17, true, 458), (18, true, 40), (19, true, 45), (20, true, 192), (21, true, 45), (22, true, 15), (23, true, 30), (24, true, 192), (26, true, 458), (27, true, 118), (28, true, 120), (29, true, 120), (30, true, 120), (31, true, 384), (32, true, 9615), (35, true, 192), (37, true, 845), (39, true, 192), (40, true, 80), (41, true, 288), (42, true, 288), (43, true, 384), (45, true, 805), (46, true, 80), (47, true, 400), (48, true, 845), (49, true, 120), (50, true, 2015), (51, true, 45), (52, true, 360), (53, true, 40), (54, true, 40), (56, true, 384), (57, true, 45), (58, true, 45), (59, true, 45), (60, true, 15), (61, true, 30), (62, true, 360), (63, true, 405), (64, true, 360), (66, true, 165), (67, true, 845), (68, true, 80), (69, true, 440), (70, true, 845), (71, true, 80), (72, true, 440), (73, true, 40), (74, true, 40), (75, true, 485), (76, true, 845), (77, true, 845), (78, true, 40), (79, true, 40), (80, true, 440), (81, true, 845), (82, true, 192), (83, true, 965), (84, true, 925), (85, true, 965), (86, true, 970), (87, true, 1010), (88, true, 1010), (89, true, 970), (90, true, 120), (91, true, 80), (92, true, 810), (93, true, 360), (94, true, 320), (95, true, 45), (96, true, 360), (97, true, 360), (98, true, 405), (99, true, 360), (100, true, 360), (101, true, 360), (102, true, 405), (103, true, 765), (104, true, 360), (105, true, 405), (106, true, 405), (107, true, 365), (108, true, 40), (109, true, 360), (110, true, 45), (112, true, 120), (113, false, 2015), (114, true, 165), (115, false, 9615)])
    (bcert := [(1132, false, 405), (1133, false, 405), (1134, false, 405), (1156, false, 405), (1157, false, 405), (1158, false, 405), (1160, false, 405), (1161, false, 360), (1196, false, 405), (1197, false, 320), (1198, false, 45), (1260, false, 405), (1261, false, 45), (1262, false, 405), (1284, false, 405), (1285, false, 45), (1286, false, 405), (1288, false, 45), (1388, false, 405), (1390, false, 405), (1412, false, 405), (1414, false, 405), (1452, false, 40), (1644, false, 405), (1645, false, 360), (1646, false, 45), (1668, false, 405), (1669, false, 360), (1670, false, 45), (1672, false, 405), (1673, false, 360), (1708, false, 365), (1709, false, 320), (1710, false, 5), (1772, false, 45), (1774, false, 45), (1796, false, 45), (1798, false, 45), (1800, false, 45)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
