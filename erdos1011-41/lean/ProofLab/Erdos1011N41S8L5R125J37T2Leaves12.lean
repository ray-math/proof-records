import ProofLab.Erdos1011N41S8L5R125J37T2Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse12)
    (cert := [(0, true, 6), (1, true, 10), (3, true, 8), (4, true, 4), (5, true, 6), (7, true, 4), (8, true, 2), (9, true, 2), (10, true, 4), (11, true, 2), (13, true, 2), (14, true, 4), (15, true, 4), (16, true, 22), (17, true, 4), (18, true, 16), (19, true, 4), (20, true, 2), (21, true, 10), (22, true, 2), (23, true, 4), (24, true, 2), (25, true, 6), (26, true, 28), (27, true, 8), (28, true, 4), (29, true, 2), (30, true, 8), (31, true, 28), (34, true, 8), (35, true, 4), (36, true, 2), (37, true, 2), (38, true, 4), (39, true, 10), (41, true, 2), (43, true, 6), (44, true, 2), (45, true, 2), (46, true, 4), (47, true, 4), (49, true, 4), (50, true, 4), (52, true, 6), (54, true, 2), (56, true, 6), (57, true, 2), (58, true, 2), (59, true, 1), (60, true, 8), (61, true, 24), (62, true, 2), (64, true, 10), (65, true, 2), (66, true, 6), (67, true, 2), (68, true, 2), (69, true, 6), (70, true, 2), (71, true, 4), (72, true, 6), (73, true, 4), (76, true, 2), (77, true, 2), (78, true, 22), (79, false, 18), (80, false, 8), (81, false, 28), (82, false, 6), (83, true, 12), (84, false, 30)])
    (bcert := [(1126, false, 6), (1134, false, 6), (1142, false, 6), (1158, false, 6), (1166, false, 6), (1190, false, 6), (1198, false, 6), (1206, false, 6), (1222, false, 6), (1230, false, 6), (1252, false, 4), (1253, false, 4), (1256, false, 4), (1260, false, 4), (1261, false, 4), (1268, false, 4), (1284, false, 4), (1285, false, 2), (1288, false, 2), (1292, false, 4), (1293, false, 2), (1316, false, 4), (1317, false, 4), (1320, false, 4), (1324, false, 4), (1325, false, 4), (1332, false, 4), (1348, false, 4), (1349, false, 2), (1352, false, 2), (1356, false, 4), (1357, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse12)
    (cert := [(0, true, 24), (1, true, 30), (2, true, 2), (3, true, 22), (4, true, 22), (5, true, 16), (6, true, 2), (7, true, 10), (10, true, 18), (11, true, 8), (12, true, 12), (14, true, 8), (15, true, 16), (16, true, 84), (17, true, 10), (18, true, 54), (19, true, 8), (20, true, 20), (21, true, 32), (22, true, 8), (24, true, 4), (25, true, 16), (26, true, 124), (27, true, 34), (28, true, 22), (30, true, 18), (32, true, 20), (33, true, 18), (35, true, 22), (36, true, 10), (37, true, 8), (38, true, 18), (39, true, 40), (40, true, 4), (42, true, 4), (47, true, 18), (48, true, 4), (51, true, 4), (52, true, 22), (53, true, 4), (55, true, 4), (59, true, 9), (60, true, 4), (61, true, 74), (62, true, 8), (63, true, 4), (64, true, 20), (66, true, 4), (69, true, 4), (71, true, 16), (72, true, 4), (73, true, 4), (74, true, 2), (75, true, 10), (77, true, 4), (78, true, 84), (79, false, 54), (80, false, 34), (81, false, 124), (82, false, 18), (83, true, 52), (84, true, 20)])
    (bcert := [(1126, false, 4), (1134, false, 4), (1142, false, 4), (1158, false, 4), (1166, false, 4), (1190, false, 4), (1198, false, 4), (1206, false, 4), (1222, false, 4), (1230, false, 4), (1252, false, 16), (1253, false, 16), (1256, false, 16), (1257, false, 12), (1260, false, 16), (1261, false, 4), (1268, false, 16), (1272, false, 12), (1284, false, 16), (1288, false, 4), (1292, false, 16), (1300, false, 12), (1316, false, 16), (1317, false, 4), (1320, false, 4), (1324, false, 16), (1325, false, 4), (1332, false, 16), (1348, false, 16), (1352, false, 4), (1356, false, 16), (1364, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
