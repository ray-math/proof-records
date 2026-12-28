import ProofLab.Erdos1011N41S8L5R111J97T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J97t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 97 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 97 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J97t2_sparse4)
    (cert := [(0, true, 418), (1, true, 418), (2, true, 330), (3, true, 330), (4, true, 198), (5, true, 220), (6, true, 220), (7, true, 30), (11, true, 418), (12, true, 418), (13, true, 30), (14, true, 220), (15, true, 220), (16, true, 220), (17, true, 20), (18, true, 110), (19, true, 198), (20, true, 198), (21, true, 154), (22, true, 198), (23, true, 352), (24, true, 20), (25, true, 10), (26, true, 20), (27, true, 30), (28, true, 30), (29, true, 20), (30, true, 30), (31, true, 30), (32, true, 60), (33, true, 300), (34, true, 250), (35, true, 270), (36, true, 300), (37, true, 20), (38, true, 40), (39, true, 250), (40, true, 250), (41, true, 55), (42, true, 30), (43, true, 80), (44, true, 418), (45, true, 418), (46, true, 476), (47, true, 330), (48, true, 156), (49, true, 20), (50, true, 20), (51, true, 20), (52, true, 20), (53, true, 68), (54, true, 88), (55, true, 88), (60, true, 836)])
    (bcert := [(1140, false, 88), (1142, false, 88), (1144, false, 88), (1172, false, 88), (1204, false, 88), (1236, false, 88), (1252, false, 156), (1253, false, 156), (1254, false, 156), (1256, false, 156), (1257, false, 156), (1260, false, 156), (1262, false, 156), (1268, false, 88), (1270, false, 88), (1272, false, 88), (1284, false, 156), (1285, false, 68), (1286, false, 68), (1288, false, 68), (1289, false, 68), (1292, false, 68), (1294, false, 68), (1300, false, 88), (1316, false, 156), (1317, false, 68), (1318, false, 68), (1320, false, 68), (1321, false, 68), (1324, false, 68), (1326, false, 68), (1332, false, 88), (1348, false, 156), (1349, false, 68), (1350, false, 68), (1352, false, 68), (1353, false, 68), (1356, false, 68), (1358, false, 68), (1364, false, 88)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J97t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J97t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 97 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 97 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J97t2_sparse4)
    (cert := [(8, true, 1), (9, true, 1), (10, true, 1), (46, true, 1), (58, false, 1), (59, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J97t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
