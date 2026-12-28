import ProofLab.Erdos1011N41S8L5R31J5T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R31J5t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 31 5 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 31 5 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R31J5t2_sparse6)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (7, true, 10), (10, true, 10), (12, true, 12), (13, true, 2), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 110), (23, true, 22), (25, true, 22), (27, true, 8), (28, true, 10), (29, true, 4), (30, true, 10), (31, true, 10), (32, true, 2), (33, true, 22), (35, true, 44), (37, true, 10), (38, true, 10), (40, true, 2), (42, true, 10), (43, true, 6), (44, true, 6), (45, true, 11), (55, true, 10), (56, true, 30), (57, true, 10), (58, false, 110)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R31J5t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R31J5t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 31 5 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 31 5 2 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R31J5t2_sparse6)
    (cert := [(0, true, 10), (3, true, 5), (4, true, 6), (5, true, 4), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (11, true, 2), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 8), (20, true, 8), (22, true, 8), (24, true, 2), (26, true, 2), (30, true, 1), (32, true, 5), (34, true, 1), (36, true, 5), (39, true, 6), (41, true, 2), (42, true, 4), (43, true, 1), (44, true, 1), (46, true, 3), (47, true, 6), (48, true, 4), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 8), (56, true, 30), (57, true, 8), (58, true, 8)])
    (bcert := [(1156, false, 4), (1157, false, 4), (1158, false, 4), (1160, false, 4), (1161, false, 4), (1164, false, 4), (1166, false, 4), (1172, false, 4), (1174, false, 4), (1176, false, 4), (1188, false, 4), (1189, false, 4), (1190, false, 4), (1192, false, 4), (1193, false, 4), (1196, false, 4), (1198, false, 4), (1204, false, 4), (1206, false, 4), (1208, false, 4), (1220, false, 4), (1221, false, 4), (1222, false, 4), (1224, false, 4), (1225, false, 4), (1228, false, 4), (1230, false, 4), (1236, false, 4), (1238, false, 4), (1240, false, 4), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1257, false, 2), (1260, false, 2), (1261, false, 2), (1262, false, 2), (1268, false, 2), (1284, false, 2), (1300, false, 2), (1316, false, 2), (1332, false, 2), (1348, false, 2), (1364, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R31J5t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
