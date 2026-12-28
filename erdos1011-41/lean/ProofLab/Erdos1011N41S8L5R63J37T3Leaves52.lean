import ProofLab.Erdos1011N41S8L5R63J37T3Sparse52

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf104 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse52)
    (cert := [(0, true, 11), (3, true, 16), (4, true, 2), (5, true, 7), (7, true, 1), (9, true, 1), (10, true, 13), (14, true, 2), (16, true, 2), (17, true, 8), (18, true, 2), (19, true, 22), (20, true, 3), (21, true, 21), (25, true, 5), (26, true, 91), (29, true, 2), (31, true, 5), (32, true, 1), (33, true, 9), (34, true, 11), (35, true, 9), (36, true, 12), (37, true, 4), (38, true, 2), (39, true, 10), (40, true, 35), (41, true, 2), (42, true, 7), (43, true, 10), (44, true, 14), (45, true, 2), (46, true, 6), (47, true, 25), (48, true, 7), (50, true, 3), (51, true, 2), (53, true, 6), (55, true, 9), (56, true, 2), (58, true, 3), (59, true, 2), (60, true, 9), (61, true, 11), (63, true, 9), (65, true, 1), (66, true, 15), (67, true, 12), (68, true, 2), (69, true, 5), (70, true, 2), (71, true, 8), (72, true, 2), (73, true, 3), (74, true, 5), (75, true, 2), (76, true, 3), (77, true, 1), (78, true, 9), (79, true, 11), (80, true, 9), (81, true, 2), (82, true, 5), (83, true, 2), (84, true, 7), (85, true, 1), (86, true, 2), (87, true, 4), (88, true, 5), (89, true, 2), (90, true, 3), (91, true, 2), (92, true, 9), (93, true, 11), (94, true, 9), (95, true, 3), (96, true, 5), (97, true, 2), (98, true, 2), (99, true, 2), (100, true, 2), (101, true, 1), (102, true, 12), (103, true, 6), (104, false, 22), (105, false, 91), (106, false, 21), (107, true, 43), (108, true, 29), (109, true, 22)])
    (bcert := [(1188, false, 5), (1189, false, 5), (1190, false, 5), (1192, false, 5), (1193, false, 2), (1196, false, 5), (1197, false, 1), (1198, false, 5), (1204, false, 5), (1206, false, 3), (1220, false, 5), (1221, false, 4), (1222, false, 1), (1224, false, 3), (1225, false, 2), (1228, false, 1), (1230, false, 1), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1262, false, 2), (1268, false, 2), (1270, false, 2), (1284, false, 2), (1285, false, 1), (1316, false, 2), (1318, false, 2), (1324, false, 2), (1326, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse52_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf105 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse52)
    (cert := [(1, true, 4), (2, true, 3), (3, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (8, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 3), (15, true, 2), (19, true, 28), (20, true, 1), (22, true, 4), (23, true, 4), (24, true, 4), (26, true, 3), (27, true, 1), (28, true, 1), (30, true, 5), (36, true, 4), (37, true, 4), (38, true, 4), (39, true, 4), (41, true, 1), (42, true, 5), (43, true, 4), (46, true, 4), (49, true, 1), (50, true, 5), (52, true, 5), (54, true, 9), (57, true, 1), (62, true, 1), (64, true, 1), (65, true, 1), (67, true, 4), (68, true, 4), (102, true, 4), (103, true, 7), (104, false, 28), (105, false, 3), (106, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse52_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
