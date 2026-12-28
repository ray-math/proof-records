import ProofLab.Erdos1011N41S8L5R111J37T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t2_sparse5)
    (cert := [(0, true, 11), (1, true, 2), (2, true, 11), (4, true, 3), (5, true, 3), (6, true, 16), (7, true, 10), (8, true, 8), (9, true, 8), (10, true, 10), (11, true, 8), (13, true, 3), (14, true, 5), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 3), (20, true, 32), (21, true, 19), (22, true, 5), (23, true, 3), (24, true, 95), (26, true, 5), (27, true, 3), (29, true, 5), (31, true, 6), (32, true, 10), (33, true, 5), (34, true, 5), (36, true, 13), (38, true, 5), (39, true, 3), (40, true, 18), (43, true, 3), (47, true, 10), (48, true, 1), (51, true, 5), (52, true, 1), (53, true, 8), (55, true, 8), (56, true, 3), (57, true, 3), (59, true, 16), (61, true, 3), (63, true, 1), (64, true, 28), (65, true, 11), (66, true, 8), (67, true, 11), (68, true, 5), (69, true, 3), (70, true, 5), (71, true, 8), (72, true, 3), (73, true, 3), (74, true, 8), (75, true, 8), (76, true, 3), (77, true, 3), (78, true, 5), (79, true, 32), (80, false, 19), (81, false, 95)])
    (bcert := [(1140, false, 3), (1142, false, 3), (1144, false, 3), (1172, false, 3), (1176, false, 3), (1204, false, 3), (1206, false, 3), (1252, false, 8), (1253, false, 8), (1254, false, 8), (1256, false, 8), (1257, false, 8), (1260, false, 8), (1261, false, 5), (1262, false, 8), (1284, false, 8), (1285, false, 3), (1286, false, 5), (1288, false, 3), (1289, false, 3), (1292, false, 5), (1294, false, 5), (1316, false, 8), (1318, false, 8), (1324, false, 8), (1326, false, 8), (1348, false, 5), (1350, false, 5), (1356, false, 5), (1358, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t2_sparse5)
    (cert := [(0, true, 28), (1, true, 28), (2, true, 103), (3, true, 6), (4, true, 22), (6, true, 28), (8, true, 28), (9, true, 6), (11, true, 28), (12, true, 14), (13, true, 22), (18, true, 22), (19, true, 2), (20, true, 147), (21, true, 119), (23, true, 22), (25, true, 28), (27, true, 22), (28, true, 2), (30, true, 64), (35, true, 28), (37, true, 14), (41, true, 28), (42, true, 14), (43, true, 22), (44, true, 75), (45, true, 2), (46, true, 2), (47, true, 6), (48, true, 58), (49, true, 4), (50, true, 17), (52, true, 23), (54, true, 22), (58, true, 22), (60, true, 1), (62, true, 20), (64, true, 119), (65, true, 28), (66, true, 22), (79, true, 147), (80, false, 119), (81, true, 28), (82, false, 77)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
