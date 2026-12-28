import ProofLab.Erdos1011N41S8L5R111J101T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J101t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J101t2_sparse4)
    (cert := [(0, true, 36), (1, true, 26), (2, true, 26), (3, true, 18), (4, true, 18), (5, true, 6), (6, true, 18), (7, true, 6), (8, true, 18), (9, true, 24), (10, true, 6), (11, true, 18), (12, true, 18), (13, true, 18), (14, true, 20), (15, true, 18), (16, true, 12), (17, true, 6), (18, true, 32), (19, true, 18), (20, true, 12), (21, true, 6), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 16), (26, true, 2), (27, true, 4), (28, true, 14), (29, true, 9), (30, true, 38), (31, true, 38), (32, true, 42), (33, true, 42), (34, true, 44), (35, true, 18), (36, true, 28), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 26), (41, true, 2), (42, true, 18), (43, true, 2), (44, true, 6), (45, true, 18), (46, true, 20), (47, true, 24), (48, true, 32)])
    (bcert := [(1140, false, 2), (1142, false, 2), (1144, false, 2), (1172, false, 2), (1176, false, 2), (1204, false, 2), (1208, false, 2), (1236, false, 2), (1240, false, 2), (1252, false, 26), (1253, false, 26), (1254, false, 26), (1256, false, 26), (1257, false, 20), (1260, false, 26), (1261, false, 6), (1262, false, 26), (1284, false, 26), (1285, false, 20), (1286, false, 24), (1288, false, 26), (1289, false, 20), (1292, false, 6), (1294, false, 6), (1316, false, 26), (1317, false, 20), (1318, false, 24), (1320, false, 26), (1321, false, 20), (1324, false, 6), (1326, false, 6), (1348, false, 26), (1349, false, 20), (1350, false, 24), (1352, false, 26), (1353, false, 20), (1356, false, 6), (1358, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J101t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
