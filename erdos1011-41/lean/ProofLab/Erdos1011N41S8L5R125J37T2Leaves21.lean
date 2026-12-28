import ProofLab.Erdos1011N41S8L5R125J37T2Sparse21

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf42 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse21)
    (cert := [(0, true, 10), (1, true, 7), (2, true, 10), (4, true, 7), (5, true, 9), (6, true, 21), (7, true, 7), (8, true, 10), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 7), (14, true, 1), (18, true, 14), (19, true, 21), (20, true, 7), (21, true, 3), (23, true, 3), (24, true, 40), (26, true, 7), (27, true, 7), (28, true, 1), (29, true, 9), (30, true, 1), (31, true, 6), (33, true, 3), (34, true, 7), (35, true, 7), (36, true, 7), (37, true, 15), (41, true, 3), (42, true, 1), (43, true, 9), (45, true, 2), (49, true, 2), (52, true, 8), (55, true, 3), (57, true, 1), (59, true, 3), (60, true, 3), (61, true, 10), (63, true, 6), (68, true, 3), (71, true, 3), (72, true, 3), (73, true, 3), (74, true, 3), (77, true, 28), (78, false, 17), (79, true, 7), (80, false, 40)])
    (bcert := [(1126, false, 3), (1134, false, 3), (1142, false, 3), (1158, false, 3), (1166, false, 3), (1190, false, 3), (1198, false, 3), (1206, false, 3), (1222, false, 3), (1230, false, 3), (1252, false, 3), (1253, false, 3), (1256, false, 3), (1257, false, 3), (1260, false, 3), (1261, false, 3), (1268, false, 3), (1284, false, 3), (1285, false, 3), (1288, false, 3), (1289, false, 3), (1292, false, 3), (1293, false, 3), (1316, false, 3), (1317, false, 3), (1320, false, 3), (1321, false, 3), (1324, false, 3), (1325, false, 3), (1332, false, 3), (1348, false, 3), (1349, false, 3), (1352, false, 3), (1353, false, 3), (1356, false, 3), (1357, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse21_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf43 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse21)
    (cert := [(0, true, 3), (1, true, 7), (3, true, 24), (5, true, 10), (6, true, 131), (7, true, 24), (8, true, 71), (10, true, 17), (11, true, 17), (13, true, 3), (14, true, 17), (15, true, 3), (16, true, 7), (17, true, 10), (18, true, 107), (19, true, 131), (20, true, 24), (21, true, 3), (22, true, 3), (23, true, 3), (25, true, 24), (26, true, 24), (28, true, 17), (29, true, 41), (30, true, 17), (31, true, 7), (32, true, 24), (33, true, 10), (35, true, 3), (38, true, 24), (39, true, 3), (40, true, 3), (42, true, 17), (43, true, 41), (44, true, 51), (46, true, 17), (47, true, 17), (48, true, 10), (49, true, 34), (50, true, 3), (51, true, 17), (53, true, 3), (54, true, 3), (56, true, 5), (58, true, 7), (60, true, 27), (61, true, 27), (62, true, 24), (63, true, 3), (64, true, 3), (65, true, 3), (66, true, 3), (67, true, 3), (68, true, 3), (69, true, 3), (70, true, 3), (71, true, 3), (72, true, 3), (75, true, 3), (77, true, 155), (78, false, 110), (79, true, 24), (80, true, 24), (81, false, 61)])
    (bcert := [(1252, false, 3), (1253, false, 3), (1256, false, 3), (1257, false, 3), (1260, false, 3), (1268, false, 3), (1272, false, 3), (1284, false, 3), (1285, false, 3), (1288, false, 3), (1289, false, 3), (1300, false, 3), (1304, false, 3), (1316, false, 3), (1324, false, 3), (1332, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse21_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
