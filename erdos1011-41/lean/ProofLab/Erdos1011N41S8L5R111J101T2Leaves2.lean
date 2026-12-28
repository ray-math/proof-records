import ProofLab.Erdos1011N41S8L5R111J101T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J101t2_sparse2)
    (cert := [(0, true, 7), (1, true, 5), (2, true, 15), (3, true, 15), (6, true, 6), (7, true, 1), (8, true, 4), (9, true, 1), (10, true, 5), (11, true, 1), (13, true, 5), (14, true, 1), (15, true, 11), (16, true, 11), (19, true, 20), (21, true, 6), (23, true, 10), (24, true, 6), (26, true, 1), (27, true, 5), (28, true, 1), (29, true, 11), (30, true, 6), (32, true, 5), (33, true, 4), (36, true, 5), (37, true, 4), (41, true, 6), (44, true, 5), (46, true, 2), (47, true, 2), (49, true, 6), (51, true, 3), (52, true, 11), (53, true, 11), (54, true, 12), (55, true, 12), (56, true, 16), (57, true, 6), (58, true, 9), (59, true, 5), (60, true, 4), (61, true, 5), (62, true, 4), (63, true, 5), (64, true, 4), (65, true, 5), (66, true, 4), (68, true, 1), (69, true, 4), (70, true, 5), (71, false, 20), (73, true, 10), (74, true, 22), (75, true, 6)])
    (bcert := [(1140, false, 4), (1142, false, 4), (1144, false, 4), (1172, false, 4), (1176, false, 4), (1204, false, 4), (1208, false, 4), (1236, false, 4), (1240, false, 4), (1252, false, 5), (1253, false, 5), (1254, false, 5), (1256, false, 5), (1260, false, 5), (1262, false, 5), (1284, false, 5), (1286, false, 1), (1288, false, 5), (1316, false, 5), (1318, false, 1), (1320, false, 5), (1348, false, 5), (1350, false, 1), (1352, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J101t2_sparse2)
    (cert := [(0, true, 10), (2, true, 4), (3, true, 6), (4, true, 2), (5, true, 4), (6, true, 6), (9, true, 2), (11, true, 2), (12, true, 6), (14, true, 2), (17, true, 4), (18, true, 2), (20, true, 6), (21, true, 6), (22, true, 48), (24, true, 6), (25, true, 4), (26, true, 2), (28, true, 2), (29, true, 10), (31, true, 6), (33, true, 2), (34, true, 6), (35, true, 6), (37, true, 2), (38, true, 6), (39, true, 6), (40, true, 6), (42, true, 12), (43, true, 6), (45, true, 6), (46, true, 4), (47, true, 4), (48, true, 12), (50, true, 3), (52, true, 4), (53, true, 10), (54, true, 10), (55, true, 10), (56, true, 10), (57, true, 6), (58, true, 6), (60, true, 2), (62, true, 2), (64, true, 2), (65, true, 4), (66, true, 2), (67, true, 2), (68, true, 2), (71, true, 6), (72, false, 48)])
    (bcert := [(1140, false, 2), (1142, false, 2), (1144, false, 2), (1172, false, 2), (1176, false, 2), (1204, false, 2), (1208, false, 2), (1236, false, 2), (1240, false, 2), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1257, false, 4), (1260, false, 4), (1262, false, 4), (1284, false, 4), (1285, false, 4), (1286, false, 2), (1288, false, 4), (1289, false, 4), (1316, false, 4), (1317, false, 4), (1318, false, 2), (1320, false, 4), (1321, false, 4), (1348, false, 4), (1349, false, 4), (1350, false, 2), (1352, false, 4), (1353, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
