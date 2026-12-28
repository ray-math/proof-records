import ProofLab.Erdos1011N41S8L5R61J37T2Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t2_sparse9)
    (cert := [(0, true, 8), (1, true, 2), (2, true, 8), (3, true, 8), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 14), (9, true, 2), (10, true, 6), (11, true, 2), (12, true, 8), (13, true, 8), (14, true, 2), (15, true, 14), (16, true, 14), (17, true, 2), (18, true, 4), (19, true, 2), (20, true, 4), (21, true, 2), (22, true, 2), (23, true, 1), (24, true, 2), (25, true, 1), (26, true, 1), (27, true, 14), (28, true, 8), (29, true, 12), (30, true, 3), (31, true, 3), (32, true, 3), (33, true, 3), (34, true, 3), (35, true, 6), (36, true, 6), (37, true, 14), (38, true, 2), (39, true, 6), (40, true, 2), (42, true, 2), (44, true, 14), (45, true, 28)])
    (bcert := [(1126, false, 9), (1134, false, 9), (1142, false, 9), (1158, false, 9), (1166, false, 3), (1174, false, 3), (1188, false, 9), (1189, false, 9), (1190, false, 6), (1192, false, 9), (1193, false, 3), (1196, false, 9), (1197, false, 3), (1198, false, 6), (1204, false, 9), (1206, false, 6), (1208, false, 9), (1220, false, 9), (1221, false, 9), (1222, false, 6), (1224, false, 3), (1225, false, 3), (1228, false, 3), (1229, false, 3), (1236, false, 3), (1240, false, 3), (1252, false, 9), (1253, false, 9), (1254, false, 6), (1256, false, 9), (1257, false, 3), (1260, false, 9), (1261, false, 3), (1262, false, 6), (1268, false, 9), (1270, false, 6), (1272, false, 9), (1284, false, 9), (1285, false, 9), (1286, false, 6), (1288, false, 3), (1289, false, 3), (1292, false, 3), (1293, false, 3), (1300, false, 3), (1304, false, 3), (1316, false, 6), (1317, false, 6), (1318, false, 3), (1320, false, 6), (1324, false, 6), (1326, false, 3), (1332, false, 6), (1334, false, 3), (1336, false, 6), (1348, false, 6), (1349, false, 6), (1350, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
