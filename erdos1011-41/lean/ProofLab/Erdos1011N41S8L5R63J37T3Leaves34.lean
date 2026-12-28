import ProofLab.Erdos1011N41S8L5R63J37T3Sparse34

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf68 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse34)
    (cert := [(0, true, 69), (3, true, 128), (4, true, 47), (6, true, 85), (7, true, 26), (8, true, 68), (9, true, 85), (10, true, 44), (11, true, 26), (12, true, 33), (13, true, 26), (14, true, 17), (15, true, 35), (16, true, 25), (17, true, 35), (18, true, 35), (20, true, 25), (22, true, 95), (23, true, 117), (24, true, 34), (26, true, 9), (28, true, 377), (29, true, 35), (30, true, 628), (31, true, 35), (33, true, 260), (35, true, 9), (36, true, 70), (37, true, 25), (38, true, 9), (39, true, 34), (40, true, 9), (41, true, 420), (42, true, 326), (43, true, 84), (44, true, 21), (46, true, 104), (47, true, 105), (49, true, 70), (51, true, 105), (52, true, 70), (53, true, 34), (54, true, 143), (55, true, 26), (56, true, 104), (57, true, 70), (58, true, 174), (59, true, 69), (60, true, 34), (61, true, 34), (62, true, 69), (63, true, 35), (65, true, 69), (66, true, 128), (67, true, 26), (69, true, 34), (70, true, 25), (71, true, 25), (72, true, 25), (73, true, 34), (74, true, 9), (75, true, 9), (76, true, 25), (77, true, 9), (78, true, 34), (79, true, 9), (80, true, 34), (81, true, 34), (82, true, 34), (83, true, 34), (84, true, 34), (85, true, 34), (86, true, 34), (87, true, 34), (88, true, 34), (89, true, 9), (90, true, 25), (91, true, 34), (92, true, 420), (93, false, 326), (94, true, 377), (95, false, 628), (96, false, 117), (97, true, 169), (98, false, 295)])
    (bcert := [(1188, false, 34), (1189, false, 34), (1190, false, 34), (1192, false, 34), (1196, false, 34), (1197, false, 25), (1198, false, 34), (1204, false, 34), (1206, false, 34), (1220, false, 34), (1222, false, 25), (1224, false, 34), (1228, false, 25), (1230, false, 25), (1252, false, 34), (1253, false, 34), (1254, false, 34), (1256, false, 34), (1260, false, 34), (1261, false, 34), (1262, false, 34), (1268, false, 34), (1270, false, 9), (1284, false, 34), (1286, false, 9), (1288, false, 34), (1292, false, 9), (1294, false, 9), (1316, false, 34), (1317, false, 25), (1318, false, 34), (1324, false, 34), (1325, false, 25), (1326, false, 34), (1332, false, 9), (1334, false, 9)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse34_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf69 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(324, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse34)
    (cert := [(0, true, 8), (1, true, 2), (2, true, 2), (3, true, 8), (4, true, 6), (5, true, 6), (6, true, 6), (8, true, 6), (9, true, 2), (11, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 8), (25, true, 2), (27, true, 2), (28, true, 26), (30, true, 48), (32, true, 2), (34, true, 8), (36, true, 6), (37, true, 2), (41, true, 26), (42, true, 20), (43, true, 6), (45, true, 2), (46, true, 8), (47, true, 6), (48, true, 2), (50, true, 6), (53, true, 2), (54, true, 6), (55, true, 8), (56, true, 8), (57, true, 8), (58, true, 14), (59, true, 2), (62, true, 2), (64, true, 3), (65, true, 6), (66, true, 6), (67, true, 6), (68, true, 2), (92, true, 26), (93, false, 22), (94, true, 26), (95, false, 48), (97, true, 14), (98, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse34_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
