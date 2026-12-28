import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Sparse4
import ProofLab.Erdos1011N41ConditionalS10A5L9R983J597T2Rows
namespace ProofLab.Erdos1011N41
set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse4)
    (cert := [(0, true, 267), (1, true, 10), (2, true, 3), (3, true, 103), (4, true, 16), (6, true, 55), (8, true, 280), (9, true, 55), (10, true, 210), (11, true, 55), (12, true, 280), (14, true, 207), (15, true, 102), (18, true, 36), (19, true, 36), (21, true, 93), (22, true, 15), (24, true, 13), (25, true, 36), (26, true, 13), (27, true, 89), (28, true, 89), (29, true, 13), (30, true, 36), (31, true, 108), (33, true, 37), (36, true, 28), (37, true, 44), (39, true, 267), (40, true, 102), (41, true, 36), (42, true, 102), (44, true, 36), (46, true, 90), (47, true, 18), (49, true, 72), (54, true, 835), (57, true, 13), (58, true, 141), (63, true, 72), (65, true, 89), (66, true, 13), (67, true, 178), (68, true, 13), (69, true, 37), (70, true, 13), (71, true, 178), (72, true, 13), (73, true, 37), (74, true, 37), (75, true, 5), (76, true, 45), (78, true, 178), (88, true, 18), (89, true, 55), (90, true, 68), (92, true, 141), (97, true, 36), (98, true, 267), (99, true, 195), (100, true, 267), (101, true, 280), (102, true, 280), (103, true, 280), (104, true, 280), (105, true, 89), (107, true, 282), (108, true, 37), (110, true, 13), (111, true, 141), (112, true, 37), (113, true, 37), (114, true, 37), (115, true, 50), (116, true, 178), (120, true, 141), (121, true, 141), (124, true, 141), (125, true, 141), (127, true, 37), (130, true, 141), (131, true, 13), (132, true, 17), (133, false, 835), (134, true, 89), (135, true, 267), (136, true, 102), (137, true, 102)])
    (bcert := [(1132, false, 141), (1133, false, 141), (1134, false, 141), (1156, false, 141), (1157, false, 141), (1158, false, 141), (1160, false, 141), (1161, false, 128), (1196, false, 141), (1197, false, 128), (1260, false, 141), (1261, false, 104), (1262, false, 141), (1284, false, 141), (1285, false, 104), (1286, false, 141), (1288, false, 104), (1289, false, 91), (1388, false, 141), (1390, false, 141), (1412, false, 141), (1414, false, 141), (1644, false, 141), (1645, false, 128), (1668, false, 141), (1669, false, 128), (1672, false, 141), (1673, false, 128), (1708, false, 141), (1709, false, 128), (1772, false, 104), (1773, false, 91), (1796, false, 104), (1797, false, 91), (1800, false, 104), (1801, false, 91)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_cond_s10a5l9_R983J597t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ n41ConditionalR983Rows ++ [⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], some (1 : Int), none⟩, ⟨[(868, (1 : Int))], some (1 : Int), none⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse4)
    (cert := [(0, true, 140), (3, true, 70), (4, true, 15), (5, true, 15), (7, true, 77), (8, true, 140), (10, true, 140), (12, true, 82), (13, true, 15), (14, true, 70), (15, true, 25), (16, true, 15), (17, true, 33), (18, true, 24), (19, true, 24), (20, true, 1), (21, true, 71), (23, true, 10), (25, true, 24), (30, true, 24), (31, true, 71), (32, true, 1), (33, true, 15), (34, true, 15), (35, true, 15), (36, true, 48), (38, true, 1375), (41, true, 24), (43, true, 125), (44, true, 24), (45, true, 15), (46, true, 36), (47, true, 36), (48, true, 48), (50, true, 115), (51, true, 15), (52, true, 60), (53, true, 125), (55, true, 15), (56, true, 215), (59, true, 45), (60, true, 10), (61, true, 5), (62, true, 5), (64, true, 48), (74, true, 45), (77, true, 45), (79, true, 45), (80, true, 95), (81, true, 125), (82, true, 25), (83, true, 70), (84, true, 125), (85, true, 15), (86, true, 60), (87, true, 15), (90, true, 80), (91, true, 125), (93, true, 125), (94, true, 25), (95, true, 70), (96, true, 125), (97, true, 24), (98, true, 140), (99, true, 130), (100, true, 140), (101, true, 130), (102, true, 140), (103, true, 140), (104, true, 130), (105, true, 15), (106, true, 15), (107, true, 120), (108, true, 45), (109, true, 45), (111, true, 45), (114, true, 45), (115, true, 45), (116, true, 45), (117, true, 10), (118, true, 55), (119, true, 45), (120, true, 65), (121, true, 110), (122, true, 10), (123, true, 55), (124, true, 65), (125, true, 55), (126, true, 55), (128, true, 10), (129, true, 45), (133, true, 15), (134, false, 215), (135, false, 95), (136, false, 1375)])
    (bcert := [(1132, false, 55), (1133, false, 55), (1134, false, 55), (1156, false, 65), (1157, false, 65), (1158, false, 65), (1160, false, 65), (1161, false, 65), (1196, false, 55), (1197, false, 45), (1198, false, 10), (1260, false, 55), (1261, false, 10), (1262, false, 55), (1284, false, 65), (1285, false, 20), (1286, false, 65), (1288, false, 20), (1289, false, 20), (1388, false, 55), (1390, false, 55), (1412, false, 65), (1414, false, 65), (1644, false, 55), (1645, false, 55), (1646, false, 10), (1668, false, 65), (1669, false, 65), (1670, false, 20), (1672, false, 65), (1673, false, 65), (1708, false, 45), (1709, false, 45), (1772, false, 10), (1773, false, 10), (1774, false, 10), (1796, false, 20), (1797, false, 20), (1798, false, 20), (1800, false, 20), (1801, false, 20)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_cond_s10a5l9_R983J597t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

end ProofLab.Erdos1011N41
