import ProofLab.Erdos1011N41S8L5R47J37T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R47J37t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 2 ++ [⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 2 ++ [⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R47J37t2_sparse6)
    (cert := [(0, true, 43), (2, true, 20), (3, true, 43), (4, true, 15), (5, true, 56), (7, true, 43), (10, true, 13), (11, true, 2), (12, true, 7), (13, true, 23), (15, true, 10), (16, true, 30), (17, true, 43), (18, true, 30), (19, true, 2), (20, true, 43), (21, true, 43), (22, true, 2), (23, true, 10), (24, true, 124), (27, true, 23), (28, true, 7), (29, true, 10), (31, true, 13), (32, true, 13), (34, true, 10), (37, true, 30), (39, true, 10), (40, true, 28), (41, true, 2), (42, true, 36), (43, true, 24), (44, true, 10), (47, true, 10), (49, true, 10), (51, true, 40), (54, true, 13), (56, true, 10), (57, true, 13), (58, true, 10), (59, true, 30), (61, true, 10), (62, true, 5), (63, true, 43), (64, true, 56), (65, true, 30), (66, true, 24), (67, true, 2), (68, true, 2), (69, true, 2), (70, true, 13), (71, true, 13), (72, true, 13), (73, true, 13), (74, true, 13), (75, true, 11), (76, true, 13), (77, true, 13), (78, true, 103), (79, false, 124), (80, true, 86)])
    (bcert := [(1140, false, 11), (1142, false, 11), (1144, false, 11), (1172, false, 11), (1176, false, 11), (1188, false, 24), (1189, false, 24), (1190, false, 24), (1192, false, 24), (1193, false, 11), (1196, false, 24), (1197, false, 11), (1198, false, 24), (1204, false, 11), (1206, false, 11), (1208, false, 11), (1220, false, 24), (1221, false, 11), (1222, false, 11), (1224, false, 24), (1225, false, 11), (1228, false, 11), (1230, false, 11), (1236, false, 11), (1240, false, 11), (1252, false, 13), (1253, false, 13), (1254, false, 13), (1256, false, 13), (1260, false, 13), (1262, false, 13), (1284, false, 13), (1288, false, 13), (1316, false, 13), (1317, false, 13), (1318, false, 13), (1320, false, 13), (1324, false, 13), (1326, false, 13), (1348, false, 13), (1352, false, 13)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R47J37t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R47J37t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 2 ++ [⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 2 ++ [⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R47J37t2_sparse6)
    (cert := [(0, true, 7), (1, true, 7), (6, true, 7), (7, true, 7), (8, true, 7), (9, true, 7), (12, true, 7), (14, true, 7), (15, true, 1), (16, true, 7), (17, true, 7), (18, true, 7), (23, true, 1), (25, true, 7), (26, true, 60), (28, true, 14), (30, true, 1), (33, true, 1), (35, true, 7), (36, true, 7), (38, true, 1), (40, true, 7), (41, true, 7), (42, true, 28), (45, true, 1), (46, true, 1), (48, true, 1), (50, true, 4), (52, true, 6), (53, true, 5), (55, true, 1), (60, true, 15), (61, true, 1), (62, true, 6), (63, true, 7), (65, true, 7), (78, true, 21), (79, true, 7), (80, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R47J37t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
