import ProofLab.Erdos1011N41S8L5R111J97T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J97t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 97 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 97 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J97t2_sparse6)
    (cert := [(0, true, 82), (1, true, 8), (2, true, 94), (3, true, 90), (5, true, 90), (7, true, 90), (9, true, 60), (14, true, 344), (16, true, 22), (17, true, 254), (21, true, 22), (22, true, 60), (23, true, 60), (24, true, 60), (25, true, 30), (26, true, 90), (27, true, 30), (28, true, 30), (29, true, 34), (30, true, 34), (31, true, 64), (32, true, 22), (34, true, 22), (36, true, 4), (37, true, 22), (39, true, 22), (40, true, 4), (41, true, 22), (42, true, 90), (43, true, 22), (45, true, 82), (47, true, 82), (49, true, 42), (50, true, 46), (51, true, 24), (53, true, 86), (54, true, 82), (56, true, 15), (57, true, 22), (58, true, 8), (60, true, 72), (61, true, 94), (62, true, 348), (63, true, 90), (64, true, 8), (66, true, 4), (68, true, 4), (70, true, 4), (71, true, 4), (72, true, 4), (75, true, 4), (77, true, 344), (78, false, 254)])
    (bcert := [(118, false, 60), (248, false, 18), (1140, false, 4), (1142, false, 4), (1144, false, 4), (1172, false, 4), (1176, false, 4), (1204, false, 4), (1208, false, 4), (1236, false, 4), (1240, false, 4), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1257, false, 4), (1260, false, 4), (1262, false, 4), (1284, false, 4), (1285, false, 4), (1288, false, 4), (1289, false, 4), (1316, false, 4), (1317, false, 4), (1320, false, 4), (1321, false, 4), (1348, false, 4), (1349, false, 4), (1352, false, 4), (1353, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J97t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J97t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 97 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 97 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J97t2_sparse6)
    (cert := [(0, true, 1142), (2, true, 976), (4, true, 274), (6, true, 674), (8, true, 474), (9, true, 474), (10, true, 74), (11, true, 240), (12, true, 74), (13, true, 240), (14, true, 1216), (15, true, 748), (18, true, 1216), (19, true, 74), (20, true, 240), (22, true, 474), (23, true, 474), (24, true, 474), (25, true, 274), (26, true, 440), (27, true, 514), (28, true, 194), (30, true, 200), (31, true, 948), (33, true, 74), (35, true, 228), (38, true, 74), (40, true, 228), (42, true, 624), (44, true, 50), (46, true, 374), (47, true, 378), (48, true, 120), (49, true, 74), (50, true, 300), (51, true, 250), (52, true, 206), (53, true, 446), (55, true, 424), (56, true, 137), (58, true, 150), (59, true, 50), (60, true, 1142), (61, true, 1142), (62, true, 1216), (63, true, 674), (64, true, 696), (65, true, 74), (66, true, 228), (67, true, 74), (68, true, 228), (69, true, 74), (70, true, 228), (71, true, 468), (72, true, 228), (73, true, 228), (74, true, 240), (76, true, 74), (77, true, 1964), (78, true, 1216)])
    (bcert := [(1140, false, 228), (1142, false, 228), (1144, false, 228), (1172, false, 228), (1176, false, 228), (1204, false, 228), (1208, false, 228), (1236, false, 228), (1240, false, 228), (1252, false, 468), (1253, false, 468), (1254, false, 468), (1256, false, 468), (1257, false, 394), (1260, false, 468), (1262, false, 468), (1284, false, 468), (1285, false, 394), (1286, false, 240), (1288, false, 468), (1289, false, 394), (1316, false, 468), (1317, false, 394), (1318, false, 240), (1320, false, 468), (1321, false, 394), (1348, false, 468), (1349, false, 394), (1350, false, 240), (1352, false, 468), (1353, false, 394)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J97t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
