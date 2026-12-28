import ProofLab.Erdos1011N41S8L5R111J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t2_sparse0)
    (cert := [(0, true, 3), (1, true, 5), (2, true, 8), (3, true, 3), (5, true, 6), (6, true, 5), (7, true, 5), (8, true, 5), (10, true, 5), (11, true, 9), (12, true, 7), (16, true, 1), (18, true, 7), (20, true, 16), (22, true, 1), (25, true, 1), (26, true, 1), (28, true, 1), (30, true, 24), (31, true, 7), (32, true, 5), (33, true, 8), (35, true, 13), (36, true, 14), (39, true, 1), (41, true, 5), (42, true, 4), (43, true, 5), (44, true, 7), (45, true, 9), (46, true, 3), (47, true, 9), (48, true, 10), (57, true, 7), (60, true, 1), (61, true, 7), (62, true, 7), (63, true, 6), (64, true, 6), (65, true, 5), (66, true, 2), (69, true, 1), (75, true, 1), (77, true, 1), (78, true, 1), (80, true, 1), (84, false, 16), (85, false, 24), (86, false, 24)])
    (bcert := [(236, false, 2), (1140, false, 1), (1142, false, 1), (1144, false, 1), (1172, false, 1), (1176, false, 1), (1204, false, 1), (1206, false, 1), (1208, false, 1), (1236, false, 1), (1240, false, 1), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1257, false, 1), (1260, false, 1), (1262, false, 1), (1284, false, 1), (1285, false, 1), (1288, false, 1), (1289, false, 1), (1316, false, 1), (1317, false, 1), (1318, false, 1), (1320, false, 1), (1321, false, 1), (1324, false, 1), (1326, false, 1), (1348, false, 1), (1349, false, 1), (1352, false, 1), (1353, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t2_sparse0)
    (cert := [(0, true, 33), (4, true, 3), (5, true, 22), (8, true, 53), (9, true, 30), (12, true, 2), (13, true, 1), (14, true, 8), (15, true, 1), (17, true, 4), (18, true, 2), (19, true, 48), (20, true, 104), (21, true, 5), (22, true, 8), (23, true, 4), (24, true, 5), (27, true, 5), (28, true, 8), (29, true, 4), (30, true, 9), (31, true, 2), (32, true, 2), (34, true, 6), (36, true, 4), (37, true, 1), (38, true, 4), (39, true, 5), (40, true, 4), (41, true, 4), (44, true, 2), (45, true, 6), (49, true, 14), (50, true, 26), (51, true, 9), (52, true, 48), (53, true, 33), (54, true, 7), (55, true, 21), (56, true, 1), (57, true, 3), (58, true, 1), (59, true, 21), (60, true, 21), (61, true, 27), (62, true, 2), (63, true, 29), (64, true, 30), (65, true, 4), (66, true, 50), (67, true, 4), (68, true, 1), (69, true, 13), (70, true, 21), (71, true, 1), (72, true, 1), (73, true, 1), (74, true, 21), (75, true, 21), (76, true, 25), (77, true, 25), (78, true, 21), (79, true, 17), (81, true, 8), (82, true, 4), (83, true, 1), (84, false, 104), (85, false, 9), (86, true, 133), (87, false, 48)])
    (bcert := [(1140, false, 25), (1142, false, 25), (1144, false, 25), (1172, false, 25), (1174, false, 8), (1176, false, 21), (1204, false, 25), (1206, false, 25), (1252, false, 29), (1253, false, 29), (1254, false, 29), (1256, false, 29), (1257, false, 28), (1260, false, 29), (1262, false, 29), (1268, false, 4), (1270, false, 4), (1272, false, 4), (1284, false, 29), (1285, false, 24), (1286, false, 12), (1288, false, 25), (1289, false, 24), (1292, false, 4), (1294, false, 4), (1300, false, 4), (1316, false, 29), (1317, false, 4), (1318, false, 29), (1320, false, 4), (1321, false, 3), (1324, false, 29), (1326, false, 29), (1332, false, 4), (1334, false, 4), (1348, false, 4), (1350, false, 4), (1356, false, 4), (1358, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
