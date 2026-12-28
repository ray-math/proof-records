import ProofLab.Erdos1011N41S8L5R125J37T2Sparse19

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(302, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(302, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse19)
    (cert := [(0, true, 80), (1, true, 100), (2, true, 30), (3, true, 50), (4, true, 6), (5, true, 20), (7, true, 20), (8, true, 50), (9, true, 146), (10, true, 20), (11, true, 116), (12, true, 20), (13, true, 30), (14, true, 10), (15, true, 10), (16, true, 20), (17, true, 30), (18, true, 50), (19, true, 30), (20, true, 6), (21, true, 30), (22, true, 130), (23, true, 100), (27, true, 6), (29, true, 6), (30, true, 6), (31, true, 24), (32, true, 12), (33, true, 50), (35, true, 30), (36, true, 70), (37, true, 200), (38, true, 100), (39, true, 70), (40, true, 100), (41, true, 6), (42, true, 50), (45, true, 3), (46, true, 12), (47, true, 74), (48, true, 216), (49, true, 30), (50, true, 100), (51, true, 50), (52, true, 50), (53, true, 50), (54, true, 50), (55, true, 50), (57, true, 20), (58, true, 146), (59, false, 116), (60, true, 30), (61, true, 30), (62, true, 540), (63, true, 130), (64, false, 130)])
    (bcert := [(1126, false, 50), (1134, false, 50), (1142, false, 50), (1158, false, 50), (1166, false, 50), (1190, false, 50), (1198, false, 50), (1206, false, 50), (1222, false, 50), (1230, false, 50), (1252, false, 50), (1253, false, 50), (1256, false, 50), (1257, false, 30), (1260, false, 50), (1261, false, 50), (1268, false, 50), (1284, false, 50), (1285, false, 30), (1288, false, 50), (1289, false, 30), (1292, false, 50), (1293, false, 30), (1316, false, 50), (1317, false, 50), (1320, false, 50), (1321, false, 30), (1324, false, 50), (1325, false, 50), (1332, false, 50), (1348, false, 50), (1349, false, 30), (1352, false, 50), (1353, false, 30), (1356, false, 50), (1357, false, 30)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse19_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(302, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(302, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse19)
    (cert := [(0, true, 78), (1, true, 54), (3, true, 40), (4, true, 6), (5, true, 16), (6, true, 40), (7, true, 16), (8, true, 54), (9, true, 186), (10, true, 16), (11, true, 122), (12, true, 16), (13, true, 64), (14, true, 8), (15, true, 8), (17, true, 14), (18, true, 54), (19, true, 24), (20, true, 6), (21, true, 24), (24, true, 64), (25, true, 94), (26, true, 64), (27, true, 6), (28, true, 6), (30, true, 6), (31, true, 18), (32, true, 12), (34, true, 14), (35, true, 24), (36, true, 30), (38, true, 94), (39, true, 30), (40, true, 54), (41, true, 6), (43, true, 4), (44, true, 10), (45, true, 3), (46, true, 9), (47, true, 32), (48, true, 176), (49, true, 24), (50, true, 70), (51, true, 14), (52, true, 14), (53, true, 56), (54, true, 14), (55, true, 14), (56, true, 40), (57, true, 16), (58, true, 186), (59, false, 122), (60, true, 24), (61, true, 64), (62, true, 208), (64, true, 198)])
    (bcert := [(1126, false, 14), (1134, false, 14), (1142, false, 14), (1158, false, 14), (1166, false, 14), (1190, false, 14), (1198, false, 14), (1206, false, 14), (1222, false, 14), (1230, false, 14), (1252, false, 56), (1253, false, 56), (1256, false, 56), (1257, false, 40), (1260, false, 56), (1261, false, 16), (1268, false, 56), (1272, false, 42), (1284, false, 56), (1288, false, 16), (1292, false, 56), (1300, false, 42), (1304, false, 2), (1316, false, 56), (1317, false, 16), (1320, false, 16), (1324, false, 56), (1325, false, 16), (1332, false, 56), (1336, false, 2), (1348, false, 56), (1352, false, 16), (1356, false, 56), (1364, false, 42), (1368, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse19_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
