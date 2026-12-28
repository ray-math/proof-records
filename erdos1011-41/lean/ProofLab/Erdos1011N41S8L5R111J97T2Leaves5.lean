import ProofLab.Erdos1011N41S8L5R111J97T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J97t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 97 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 97 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J97t2_sparse5)
    (cert := [(0, true, 24), (1, true, 2), (2, true, 18), (3, true, 56), (6, true, 18), (7, true, 18), (8, true, 12), (9, true, 12), (10, true, 8), (11, true, 8), (12, true, 50), (13, true, 4), (16, true, 26), (17, true, 76), (18, true, 8), (19, true, 4), (20, true, 12), (21, true, 12), (22, true, 12), (24, true, 6), (25, true, 14), (26, true, 14), (27, true, 2), (29, true, 6), (30, true, 24), (31, true, 4), (33, true, 4), (35, true, 4), (37, true, 4), (40, true, 4), (42, true, 4), (43, true, 18), (44, true, 10), (47, true, 6), (48, true, 16), (49, true, 22), (51, true, 2), (52, true, 10), (53, true, 4), (56, true, 16), (57, true, 3), (58, true, 4), (59, true, 2), (60, true, 26), (61, true, 22), (62, true, 26), (63, true, 18), (64, true, 8), (72, true, 8), (74, true, 8), (77, false, 50), (79, true, 102)])
    (bcert := [(1252, false, 8), (1253, false, 8), (1254, false, 8), (1256, false, 8), (1257, false, 8), (1260, false, 8), (1262, false, 8), (1284, false, 8), (1285, false, 8), (1286, false, 8), (1288, false, 8), (1289, false, 8), (1316, false, 8), (1317, false, 8), (1318, false, 8), (1320, false, 8), (1321, false, 8), (1348, false, 8), (1349, false, 8), (1350, false, 8), (1352, false, 8), (1353, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J97t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J97t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 97 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 97 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J97t2_sparse5)
    (cert := [(0, true, 39), (2, true, 49), (3, true, 12), (4, true, 13), (5, true, 11), (6, true, 26), (7, true, 28), (8, true, 24), (9, true, 24), (14, true, 36), (15, true, 36), (20, true, 24), (21, true, 24), (22, true, 24), (23, true, 3), (24, true, 12), (25, true, 15), (26, true, 15), (27, true, 30), (28, true, 13), (29, true, 25), (30, true, 22), (32, true, 3), (34, true, 10), (36, true, 3), (38, true, 8), (39, true, 2), (41, true, 36), (45, true, 23), (46, true, 1), (48, true, 27), (50, true, 36), (54, true, 34), (55, true, 24), (57, true, 6), (59, true, 12), (60, true, 49), (61, true, 49), (62, true, 52), (63, true, 36), (64, true, 23), (65, true, 3), (66, true, 3), (67, true, 10), (68, true, 3), (69, true, 10), (70, true, 3), (71, true, 10), (72, true, 10), (73, true, 10), (75, true, 3), (76, true, 13), (78, true, 72)])
    (bcert := [(1140, false, 13), (1142, false, 13), (1144, false, 13), (1172, false, 13), (1176, false, 10), (1204, false, 13), (1208, false, 10), (1236, false, 13), (1240, false, 10), (1252, false, 13), (1253, false, 13), (1254, false, 13), (1256, false, 13), (1257, false, 13), (1260, false, 13), (1262, false, 13), (1268, false, 3), (1270, false, 3), (1272, false, 3), (1284, false, 13), (1285, false, 10), (1288, false, 10), (1289, false, 10), (1300, false, 3), (1316, false, 13), (1317, false, 10), (1320, false, 10), (1321, false, 10), (1332, false, 3), (1348, false, 13), (1349, false, 10), (1352, false, 10), (1353, false, 10), (1364, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J97t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
