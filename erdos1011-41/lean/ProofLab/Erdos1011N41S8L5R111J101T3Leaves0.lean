import ProofLab.Erdos1011N41S8L5R111J101T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J101t3_sparse0)
    (cert := [(0, true, 22), (1, true, 26), (2, true, 4), (3, true, 220), (4, true, 22), (5, true, 79), (6, true, 14), (7, true, 8), (9, true, 4), (10, true, 4), (11, true, 4), (13, true, 12), (14, true, 198), (15, true, 6), (16, true, 2), (17, true, 7), (18, true, 65), (21, true, 8), (23, true, 12), (25, true, 12), (26, true, 7), (27, true, 14), (28, true, 14), (31, true, 6), (32, true, 8), (34, true, 6), (35, true, 22), (36, true, 7), (38, true, 8), (40, true, 4), (42, true, 7), (43, true, 7), (45, true, 8), (47, true, 12), (48, true, 15), (49, true, 7), (51, true, 4), (52, true, 7), (53, true, 14), (55, true, 7), (56, true, 8), (57, true, 6), (58, true, 9), (59, true, 8), (60, true, 15), (63, true, 19), (64, true, 29), (66, true, 7), (67, true, 15), (68, true, 30), (69, true, 30), (70, true, 220), (71, true, 87), (72, true, 14), (73, true, 8), (74, true, 4), (75, true, 12), (76, true, 12), (78, true, 8), (80, true, 4), (83, true, 8), (84, true, 12), (85, true, 8), (86, true, 4), (87, true, 8), (88, true, 8), (89, true, 8), (90, true, 8), (91, true, 12), (92, true, 8), (93, true, 8), (95, true, 4), (96, true, 4), (99, true, 8), (100, false, 198), (101, false, 73)])
    (bcert := [(1252, false, 8), (1253, false, 8), (1254, false, 8), (1256, false, 8), (1260, false, 8), (1262, false, 8), (1284, false, 8), (1286, false, 4), (1288, false, 8), (1316, false, 8), (1317, false, 8), (1318, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 101 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J101t3_sparse0)
    (cert := [(0, true, 29), (1, true, 16), (3, true, 92), (6, true, 20), (8, true, 5), (10, true, 3), (11, true, 5), (12, true, 3), (14, true, 69), (17, true, 12), (19, true, 22), (20, true, 22), (22, true, 5), (24, true, 3), (26, true, 12), (27, true, 20), (28, true, 20), (29, true, 2), (30, true, 9), (31, true, 6), (32, true, 5), (33, true, 7), (34, true, 6), (35, true, 27), (36, true, 12), (37, true, 2), (39, true, 3), (40, true, 3), (41, true, 17), (43, true, 12), (44, true, 2), (45, true, 3), (46, true, 3), (48, true, 17), (49, true, 8), (50, true, 4), (52, true, 12), (53, true, 20), (54, true, 4), (55, true, 8), (57, true, 14), (60, true, 15), (61, true, 9), (62, true, 1), (63, true, 5), (64, true, 37), (65, true, 2), (66, true, 8), (67, true, 18), (68, true, 30), (69, true, 27), (70, true, 96), (71, true, 32), (72, true, 20), (73, true, 5), (74, true, 3), (75, true, 3), (76, true, 3), (77, true, 2), (78, true, 2), (79, true, 3), (80, true, 3), (81, true, 5), (82, true, 2), (83, true, 3), (84, true, 3), (85, true, 5), (88, true, 2), (90, true, 3), (91, true, 3), (92, true, 5), (93, true, 3), (94, true, 2), (96, true, 5), (97, true, 2), (98, true, 3), (100, false, 69), (101, true, 44)])
    (bcert := [(1140, false, 2), (1142, false, 2), (1144, false, 2), (1172, false, 2), (1204, false, 2), (1236, false, 2), (1252, false, 5), (1253, false, 5), (1254, false, 5), (1256, false, 5), (1257, false, 2), (1260, false, 5), (1262, false, 5), (1268, false, 2), (1270, false, 2), (1284, false, 5), (1285, false, 3), (1286, false, 5), (1316, false, 5), (1317, false, 3), (1318, false, 5), (1348, false, 5), (1349, false, 3), (1350, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
