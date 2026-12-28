import ProofLab.Erdos1011N41S8L5R111J101T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J101t2_sparse3)
    (cert := [(0, true, 8), (1, true, 5), (2, true, 6), (3, true, 2), (4, true, 31), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 2), (9, true, 2), (10, true, 21), (11, true, 1), (12, true, 2), (13, true, 1), (14, true, 6), (15, true, 6), (16, true, 10), (17, true, 6), (18, true, 4), (19, true, 2), (21, true, 12), (23, true, 1), (25, true, 4), (28, true, 1), (29, true, 1), (31, true, 4), (33, true, 1), (35, true, 1), (36, true, 1), (37, true, 2), (38, true, 5), (39, true, 1), (40, true, 1), (42, true, 5), (44, true, 7), (46, true, 1), (47, true, 2), (48, true, 12), (49, true, 12), (50, true, 7), (51, true, 29), (52, true, 12), (53, true, 1), (54, true, 10), (59, true, 4), (62, true, 4), (65, true, 4), (67, true, 6), (68, true, 4), (69, true, 2), (70, true, 4), (71, true, 6), (72, true, 10), (73, false, 21)])
    (bcert := [(1140, false, 4), (1142, false, 4), (1144, false, 4), (1172, false, 4), (1176, false, 4), (1204, false, 4), (1208, false, 4), (1236, false, 4), (1240, false, 4), (1252, false, 6), (1253, false, 6), (1254, false, 6), (1256, false, 6), (1257, false, 6), (1260, false, 6), (1262, false, 6), (1284, false, 6), (1285, false, 6), (1286, false, 2), (1288, false, 6), (1289, false, 6), (1316, false, 6), (1317, false, 6), (1318, false, 2), (1320, false, 6), (1321, false, 6), (1348, false, 6), (1349, false, 6), (1350, false, 2), (1352, false, 6), (1353, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J101t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J101t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J101t2_sparse3)
    (cert := [(20, true, 11), (21, true, 1), (22, true, 1), (24, true, 1), (26, true, 1), (27, true, 1), (30, true, 1), (32, true, 1), (34, true, 1), (41, true, 1), (43, true, 1), (45, true, 1), (54, true, 1), (55, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 1), (60, true, 1), (61, true, 1), (62, true, 1), (63, true, 1), (64, true, 1), (65, true, 1), (66, true, 1), (67, true, 1), (68, true, 1), (74, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J101t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
