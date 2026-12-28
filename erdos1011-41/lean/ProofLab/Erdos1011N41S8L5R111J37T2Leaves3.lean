import ProofLab.Erdos1011N41S8L5R111J37T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(280, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(280, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t2_sparse3)
    (cert := [(0, true, 6), (1, true, 2), (2, true, 4), (3, true, 18), (4, true, 4), (5, true, 6), (6, true, 8), (7, true, 2), (9, true, 6), (10, true, 6), (11, true, 2), (13, true, 2), (16, true, 6), (17, true, 6), (18, true, 22), (19, true, 2), (21, true, 2), (23, true, 2), (27, true, 6), (29, true, 6), (30, true, 12), (32, true, 12), (33, true, 6), (36, true, 8), (37, true, 8), (38, true, 8), (39, true, 8), (40, true, 6), (41, true, 12), (45, true, 6), (46, true, 6), (48, true, 12), (49, true, 12), (51, true, 6), (53, true, 6), (54, true, 3), (56, true, 6), (57, true, 8), (58, true, 6), (59, true, 2), (62, true, 2), (66, true, 2), (67, false, 22), (70, false, 18), (71, false, 18), (73, true, 26)])
    (bcert := [(1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1257, false, 2), (1260, false, 2), (1262, false, 2), (1284, false, 2), (1285, false, 2), (1286, false, 2), (1288, false, 2), (1289, false, 2), (1292, false, 2), (1294, false, 2), (1316, false, 2), (1318, false, 2), (1320, false, 2), (1324, false, 2), (1326, false, 2), (1348, false, 2), (1350, false, 2), (1352, false, 2), (1356, false, 2), (1358, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t2_sparse3)
    (cert := [(0, true, 6), (3, true, 9), (6, true, 2), (7, true, 2), (8, true, 6), (10, true, 1), (12, true, 2), (14, true, 2), (15, true, 2), (16, true, 1), (18, true, 16), (20, true, 2), (22, true, 4), (24, true, 4), (25, true, 4), (26, true, 2), (27, true, 1), (28, true, 2), (29, true, 1), (30, true, 5), (31, true, 3), (34, true, 2), (35, true, 2), (37, true, 2), (40, true, 1), (42, true, 4), (43, true, 8), (44, true, 5), (47, true, 3), (50, true, 2), (51, true, 1), (52, true, 2), (53, true, 1), (55, true, 1), (56, true, 6), (57, true, 6), (58, true, 2), (59, true, 6), (60, true, 2), (61, true, 2), (62, true, 4), (63, true, 2), (64, true, 2), (65, true, 2), (67, false, 16), (68, true, 2), (69, true, 2), (70, false, 5), (71, true, 17)])
    (bcert := [(1140, false, 2), (1142, false, 2), (1144, false, 2), (1172, false, 2), (1176, false, 2), (1204, false, 2), (1206, false, 2), (1208, false, 2), (1236, false, 2), (1240, false, 2), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1257, false, 4), (1260, false, 4), (1262, false, 4), (1284, false, 4), (1285, false, 4), (1286, false, 2), (1288, false, 4), (1289, false, 4), (1316, false, 4), (1317, false, 4), (1318, false, 4), (1320, false, 4), (1321, false, 4), (1324, false, 4), (1326, false, 4), (1348, false, 4), (1349, false, 4), (1350, false, 2), (1352, false, 4), (1353, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
