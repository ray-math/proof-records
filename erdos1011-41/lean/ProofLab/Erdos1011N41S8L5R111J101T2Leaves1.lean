import ProofLab.Erdos1011N41S8L5R111J101T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J101t2_sparse1)
    (cert := [(0, true, 16), (2, true, 6), (3, true, 2), (4, true, 10), (5, true, 10), (6, true, 10), (8, true, 6), (10, true, 2), (11, true, 4), (12, true, 62), (13, true, 10), (15, true, 6), (16, true, 52), (19, true, 10), (20, true, 40), (21, true, 10), (22, true, 10), (23, true, 10), (24, true, 4), (25, true, 6), (27, true, 4), (28, true, 16), (30, true, 10), (33, true, 10), (35, true, 10), (38, true, 10), (39, true, 10), (40, true, 10), (41, true, 20), (42, true, 10), (44, true, 10), (46, true, 2), (47, true, 8), (49, true, 20), (51, true, 5), (52, true, 16), (53, true, 16), (54, true, 6), (55, true, 16), (56, true, 68), (57, true, 10), (58, true, 6), (65, true, 6), (67, true, 6), (70, false, 40), (71, true, 62), (72, true, 10), (73, false, 52)])
    (bcert := [(1252, false, 6), (1253, false, 6), (1254, false, 6), (1256, false, 6), (1257, false, 6), (1260, false, 6), (1262, false, 6), (1284, false, 6), (1285, false, 6), (1286, false, 6), (1288, false, 6), (1289, false, 6), (1316, false, 6), (1317, false, 6), (1318, false, 6), (1320, false, 6), (1321, false, 6), (1348, false, 6), (1349, false, 6), (1350, false, 6), (1352, false, 6), (1353, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 2 ++ [⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J101t2_sparse1)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 6), (4, true, 6), (6, true, 2), (7, true, 2), (9, true, 2), (13, true, 2), (14, true, 2), (17, true, 2), (18, true, 4), (19, true, 2), (20, true, 16), (21, true, 2), (22, true, 4), (23, true, 2), (26, true, 2), (28, true, 4), (29, true, 14), (30, true, 2), (31, true, 2), (32, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 4), (43, true, 4), (45, true, 2), (48, true, 4), (50, true, 4), (51, true, 1), (52, true, 4), (53, true, 4), (54, true, 2), (55, true, 4), (56, true, 6), (57, true, 2), (58, true, 4), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (68, true, 2), (69, true, 2), (70, false, 16), (72, true, 4), (73, true, 6), (74, false, 14)])
    (bcert := [(1140, false, 2), (1142, false, 2), (1144, false, 2), (1172, false, 2), (1176, false, 2), (1204, false, 2), (1208, false, 2), (1236, false, 2), (1240, false, 2), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1262, false, 2), (1284, false, 2), (1288, false, 2), (1316, false, 2), (1320, false, 2), (1348, false, 2), (1352, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
