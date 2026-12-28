import ProofLab.Erdos1011N41S9A5L7R247J149T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t3_sparse3)
    (cert := [(2, true, 1), (3, true, 1), (4, true, 1), (5, true, 1), (6, true, 1), (8, true, 1), (10, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (20, true, 1), (21, true, 1), (29, true, 1), (30, true, 1), (31, true, 1), (33, true, 9), (35, true, 1), (36, true, 1), (37, true, 2), (40, true, 1), (42, true, 1), (49, true, 1), (51, true, 1), (54, true, 2), (56, true, 1), (57, true, 1), (59, true, 1), (60, true, 1), (61, true, 2), (63, true, 4), (80, true, 1), (81, true, 1), (83, true, 2), (115, false, 1), (117, true, 1), (118, true, 1), (119, false, 9)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 3 ++ [⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t3_sparse3)
    (cert := [(0, true, 690), (1, true, 91), (4, true, 535), (5, true, 489), (6, true, 240), (7, true, 74), (8, true, 489), (9, true, 286), (10, true, 3145), (11, true, 452), (12, true, 489), (15, true, 120), (16, true, 120), (17, true, 83), (18, true, 120), (19, true, 166), (20, true, 48), (22, true, 249), (23, true, 249), (24, true, 2905), (25, true, 249), (26, true, 83), (27, true, 332), (28, true, 166), (29, true, 4501), (30, true, 4012), (31, true, 323), (32, true, 120), (34, true, 323), (35, true, 212), (36, true, 148), (38, true, 48), (39, true, 120), (41, true, 147), (42, true, 213), (43, true, 17), (44, true, 66), (45, true, 84), (46, true, 156), (47, true, 406), (48, true, 83), (50, true, 360), (52, true, 240), (53, true, 83), (55, true, 48), (56, true, 57), (57, true, 157), (58, true, 83), (59, true, 48), (62, true, 48), (64, true, 96), (65, true, 192), (66, true, 83), (67, true, 249), (68, true, 166), (69, true, 249), (70, true, 249), (71, true, 166), (72, true, 332), (73, true, 249), (74, true, 83), (75, true, 83), (76, true, 83), (77, true, 83), (78, true, 48), (79, true, 72), (81, true, 489), (82, true, 489), (83, true, 7406), (84, true, 738), (85, true, 240), (86, true, 166), (87, true, 83), (88, true, 166), (89, true, 83), (90, true, 332), (91, true, 166), (92, true, 83), (93, true, 83), (94, true, 83), (95, true, 166), (96, true, 83), (97, true, 83), (98, true, 249), (99, true, 166), (100, true, 249), (101, true, 249), (102, true, 166), (103, true, 332), (104, true, 249), (105, true, 83), (106, true, 83), (107, true, 83), (108, true, 83), (109, true, 83), (110, true, 166), (111, true, 83), (112, true, 166), (113, true, 83), (114, true, 286), (115, false, 4012), (116, false, 3154), (117, true, 4501), (118, true, 323), (119, true, 323)])
    (bcert := [(1132, false, 83), (1133, false, 83), (1134, false, 83), (1164, false, 83), (1166, false, 83), (1196, false, 83), (1198, false, 83), (1260, false, 83), (1380, false, 166), (1381, false, 166), (1382, false, 166), (1384, false, 166), (1385, false, 166), (1388, false, 83), (1389, false, 83), (1390, false, 83), (1396, false, 166), (1412, false, 166), (1414, false, 166), (1420, false, 83), (1422, false, 83), (1444, false, 166), (1446, false, 83), (1460, false, 83), (1508, false, 166), (1524, false, 166), (1572, false, 83), (1588, false, 83)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
