import ProofLab.Erdos1011N41S8L7R119J21T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R119J21t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 2 ++ [⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(141, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 2 ++ [⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(141, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R119J21t2_sparse2)
    (cert := [(0, true, 2), (1, true, 6), (3, true, 13), (4, true, 18), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 18), (10, true, 3), (11, true, 18), (14, true, 1), (15, true, 2), (16, true, 1), (17, true, 6), (18, true, 16), (19, true, 28), (21, true, 1), (22, true, 4), (23, true, 1), (24, true, 17), (26, true, 3), (28, true, 2), (29, true, 1), (30, true, 3), (32, true, 2), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 6), (40, true, 1), (41, true, 2), (42, true, 2), (43, true, 14), (44, true, 4), (47, true, 4), (48, true, 14), (53, true, 2), (54, true, 2), (55, true, 12), (56, true, 17), (57, false, 28), (58, true, 22)])
    (bcert := [(1252, false, 14), (1253, false, 14), (1254, false, 14), (1256, false, 14), (1257, false, 2), (1268, false, 14), (1269, false, 2), (1270, false, 10), (1272, false, 14), (1273, false, 2), (1284, false, 14), (1285, false, 14), (1286, false, 14), (1316, false, 14), (1318, false, 10), (1320, false, 14), (1332, false, 14), (1334, false, 10), (1336, false, 14)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R119J21t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R119J21t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 2 ++ [⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 2 ++ [⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R119J21t2_sparse2)
    (cert := [(0, true, 23), (2, true, 2), (3, true, 3), (6, true, 2), (8, true, 23), (9, true, 2), (10, true, 20), (11, true, 2), (12, true, 2), (13, true, 5), (14, true, 1), (16, true, 1), (20, true, 23), (21, true, 1), (23, true, 1), (24, true, 21), (25, true, 2), (26, true, 3), (27, true, 2), (29, true, 1), (30, true, 3), (31, true, 4), (33, true, 2), (34, true, 1), (35, true, 3), (39, true, 2), (40, true, 1), (41, true, 23), (42, true, 2), (43, true, 19), (45, true, 2), (46, true, 4), (48, true, 17), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 17), (56, true, 21), (57, true, 23)])
    (bcert := [(1132, false, 2), (1133, false, 2), (1134, false, 2), (1164, false, 2), (1166, false, 2), (1196, false, 2), (1198, false, 2), (1252, false, 17), (1253, false, 17), (1254, false, 17), (1256, false, 17), (1257, false, 17), (1268, false, 17), (1269, false, 17), (1272, false, 17), (1273, false, 17), (1284, false, 17), (1285, false, 13), (1286, false, 17), (1288, false, 13), (1289, false, 13), (1316, false, 17), (1318, false, 17)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R119J21t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
