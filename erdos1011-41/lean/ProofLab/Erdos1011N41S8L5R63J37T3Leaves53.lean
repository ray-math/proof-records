import ProofLab.Erdos1011N41S8L5R63J37T3Sparse53

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf106 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse53)
    (cert := [(0, true, 55), (2, true, 97), (3, true, 60), (5, true, 72), (6, true, 205), (7, true, 72), (8, true, 30), (9, true, 12), (10, true, 1), (11, true, 24), (13, true, 15), (14, true, 15), (15, true, 15), (16, true, 2), (17, true, 5), (18, true, 2), (19, true, 30), (20, true, 2), (21, true, 22), (22, true, 2), (23, true, 5), (24, true, 27), (26, true, 5), (27, true, 15), (28, true, 415), (29, true, 15), (30, true, 118), (31, true, 2), (32, true, 5), (33, true, 175), (34, true, 2), (35, true, 30), (36, true, 145), (38, true, 22), (39, true, 2), (40, true, 5), (41, true, 27), (42, true, 5), (43, true, 97), (44, true, 52), (45, true, 52), (46, true, 45), (49, true, 30), (50, true, 45), (54, true, 15), (55, true, 15), (57, true, 45), (58, true, 32), (59, true, 5), (60, true, 30), (61, true, 2), (62, true, 30), (63, true, 60), (64, true, 2), (66, true, 37), (67, true, 2), (68, true, 5), (69, true, 27), (70, true, 20), (71, true, 15), (72, true, 55), (73, true, 97), (74, true, 30), (75, true, 5), (76, true, 2), (77, true, 20), (78, true, 20), (79, true, 20), (80, true, 20), (81, true, 20), (82, true, 20), (83, true, 20), (84, true, 20), (85, true, 20), (86, true, 20), (87, true, 97), (88, true, 104), (89, false, 415), (90, true, 175), (91, false, 133), (92, false, 147)])
    (bcert := [(1188, false, 20), (1189, false, 20), (1190, false, 20), (1192, false, 20), (1196, false, 20), (1197, false, 20), (1198, false, 20), (1204, false, 20), (1220, false, 20), (1224, false, 20), (1252, false, 20), (1253, false, 20), (1254, false, 20), (1256, false, 20), (1260, false, 20), (1261, false, 20), (1262, false, 20), (1268, false, 20), (1284, false, 20), (1288, false, 20), (1316, false, 20), (1317, false, 20), (1318, false, 20), (1320, false, 20), (1324, false, 20), (1325, false, 20), (1326, false, 20), (1332, false, 20), (1348, false, 20), (1352, false, 20)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse53_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf107 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse53)
    (cert := [(0, true, 27), (1, true, 12), (2, true, 18), (4, true, 23), (5, true, 24), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 12), (14, true, 12), (15, true, 12), (17, true, 3), (19, true, 24), (23, true, 3), (25, true, 3), (26, true, 3), (27, true, 12), (28, true, 117), (29, true, 12), (30, true, 51), (32, true, 3), (33, true, 24), (35, true, 24), (37, true, 24), (40, true, 3), (41, true, 3), (42, true, 3), (44, true, 24), (45, true, 24), (46, true, 15), (47, true, 15), (48, true, 6), (49, true, 24), (50, true, 15), (51, true, 15), (52, true, 6), (53, true, 9), (56, true, 15), (57, true, 36), (58, true, 24), (59, true, 3), (60, true, 24), (62, true, 24), (63, true, 48), (65, true, 12), (68, true, 3), (69, true, 3), (70, true, 15), (71, true, 12), (72, true, 27), (73, true, 27), (74, true, 12), (75, true, 3), (88, true, 48), (89, false, 117), (90, true, 24), (91, false, 63), (92, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse53_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
