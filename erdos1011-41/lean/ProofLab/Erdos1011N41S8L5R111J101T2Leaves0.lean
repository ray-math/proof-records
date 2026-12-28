import ProofLab.Erdos1011N41S8L5R111J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J101t2_sparse0)
    (cert := [(0, true, 48), (1, true, 16), (2, true, 212), (4, true, 20), (5, true, 20), (6, true, 6), (7, true, 26), (9, true, 10), (13, true, 10), (15, true, 192), (17, true, 26), (21, true, 10), (24, true, 26), (25, true, 116), (26, true, 26), (28, true, 20), (29, true, 22), (30, true, 4), (32, true, 4), (33, true, 48), (34, true, 26), (36, true, 10), (37, true, 8), (38, true, 20), (39, true, 6), (40, true, 26), (43, true, 18), (45, true, 26), (46, true, 26), (48, true, 6), (49, true, 20), (50, true, 52), (51, true, 20), (52, true, 6), (53, true, 26), (57, true, 44), (60, true, 52), (61, true, 13), (62, true, 22), (63, true, 48), (64, true, 48), (65, true, 240), (66, true, 48), (67, true, 20), (68, true, 46), (70, true, 18), (72, true, 18), (74, true, 18), (75, true, 28), (76, true, 18), (77, true, 18), (78, true, 10), (80, false, 116), (81, false, 192)])
    (bcert := [(236, false, 6), (1140, false, 18), (1142, false, 18), (1144, false, 18), (1172, false, 18), (1176, false, 18), (1204, false, 18), (1208, false, 18), (1236, false, 18), (1240, false, 18), (1252, false, 28), (1253, false, 28), (1254, false, 28), (1256, false, 28), (1257, false, 28), (1260, false, 28), (1262, false, 28), (1284, false, 28), (1285, false, 28), (1286, false, 10), (1288, false, 28), (1289, false, 28), (1316, false, 28), (1317, false, 28), (1318, false, 10), (1320, false, 28), (1321, false, 28), (1348, false, 28), (1349, false, 28), (1350, false, 10), (1352, false, 28), (1353, false, 28)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J101t2_sparse0)
    (cert := [(0, true, 44), (1, true, 55), (2, true, 39), (3, true, 10), (4, true, 15), (7, true, 24), (8, true, 15), (10, true, 4), (11, true, 9), (12, true, 6), (14, true, 4), (16, true, 39), (18, true, 24), (19, true, 5), (20, true, 10), (22, true, 4), (23, true, 24), (25, true, 165), (26, true, 24), (27, true, 106), (28, true, 24), (30, true, 19), (31, true, 5), (32, true, 4), (33, true, 44), (34, true, 24), (35, true, 15), (37, true, 16), (38, true, 24), (40, true, 24), (41, true, 15), (42, true, 16), (44, true, 24), (46, true, 24), (47, true, 24), (50, true, 48), (52, true, 39), (54, true, 24), (55, true, 24), (56, true, 8), (58, true, 8), (59, true, 48), (61, true, 12), (62, true, 44), (63, true, 44), (64, true, 35), (65, true, 59), (66, true, 59), (67, true, 24), (68, true, 36), (69, true, 15), (70, true, 16), (71, true, 15), (72, true, 16), (73, true, 15), (74, true, 16), (75, true, 20), (76, true, 16), (77, true, 16), (78, true, 4), (79, true, 15), (80, false, 165), (81, true, 39), (82, false, 106)])
    (bcert := [(1140, false, 16), (1142, false, 16), (1144, false, 16), (1172, false, 16), (1176, false, 16), (1204, false, 16), (1208, false, 16), (1236, false, 16), (1240, false, 16), (1252, false, 20), (1253, false, 20), (1254, false, 20), (1256, false, 20), (1257, false, 5), (1260, false, 20), (1262, false, 20), (1284, false, 20), (1285, false, 5), (1286, false, 4), (1288, false, 20), (1289, false, 5), (1316, false, 20), (1317, false, 5), (1318, false, 4), (1320, false, 20), (1321, false, 5), (1348, false, 20), (1349, false, 5), (1350, false, 4), (1352, false, 20), (1353, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
