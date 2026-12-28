import ProofLab.Erdos1011N41S8L5R111J37T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t2_sparse7)
    (cert := [(0, true, 134), (3, true, 92), (5, true, 115), (7, true, 92), (8, true, 21), (10, true, 71), (11, true, 29), (13, true, 19), (14, true, 2), (16, true, 21), (17, true, 29), (18, true, 163), (19, true, 71), (21, true, 2), (23, true, 21), (25, true, 21), (26, true, 21), (27, true, 2), (28, true, 29), (29, true, 92), (30, true, 92), (33, true, 82), (35, true, 39), (36, true, 92), (39, true, 23), (41, true, 92), (42, true, 29), (43, true, 132), (44, true, 82), (45, true, 84), (47, true, 84), (48, true, 37), (51, true, 58), (52, true, 21), (53, true, 29), (56, true, 21), (57, true, 23), (58, true, 50), (59, true, 29), (60, true, 17), (61, true, 205), (62, true, 134), (63, true, 92), (65, true, 63), (66, true, 2), (67, true, 2), (68, true, 23), (69, true, 21), (70, true, 21), (71, true, 23), (72, true, 21), (73, true, 42), (74, true, 21), (75, true, 21), (76, true, 2), (77, true, 19), (78, true, 163), (79, false, 71), (80, true, 92), (81, true, 298), (82, true, 63)])
    (bcert := [(1140, false, 21), (1142, false, 21), (1144, false, 21), (1172, false, 21), (1176, false, 21), (1204, false, 21), (1206, false, 21), (1252, false, 42), (1253, false, 42), (1254, false, 42), (1256, false, 42), (1257, false, 42), (1260, false, 42), (1262, false, 42), (1284, false, 42), (1285, false, 42), (1286, false, 19), (1288, false, 42), (1289, false, 42), (1316, false, 42), (1317, false, 21), (1318, false, 42), (1320, false, 21), (1321, false, 21), (1324, false, 42), (1326, false, 42), (1348, false, 21), (1349, false, 21), (1350, false, 19), (1352, false, 21), (1353, false, 21)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t2_sparse7)
    (cert := [(0, true, 11), (1, true, 10), (2, true, 1), (4, true, 2), (5, true, 18), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 5), (12, true, 1), (15, true, 1), (17, true, 5), (18, true, 31), (20, true, 10), (22, true, 20), (24, true, 1), (28, true, 5), (30, true, 5), (31, true, 1), (32, true, 7), (34, true, 12), (35, true, 3), (36, true, 8), (37, true, 2), (38, true, 1), (40, true, 1), (41, true, 9), (42, true, 5), (46, true, 1), (47, true, 6), (48, true, 3), (49, true, 6), (50, true, 5), (51, true, 5), (54, true, 5), (55, true, 1), (58, true, 5), (59, true, 5), (62, true, 30), (63, true, 9), (64, true, 1), (78, true, 31), (79, true, 10), (80, false, 7), (81, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
