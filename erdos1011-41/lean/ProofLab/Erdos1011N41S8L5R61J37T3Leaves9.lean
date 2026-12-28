import ProofLab.Erdos1011N41S8L5R61J37T3Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t3_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t3_sparse9)
    (cert := [(0, true, 31), (2, true, 25), (3, true, 33), (5, true, 2), (6, true, 32), (7, true, 30), (8, true, 2), (9, true, 1), (11, true, 30), (12, true, 31), (14, true, 1), (15, true, 15), (16, true, 1), (17, true, 1), (18, true, 2), (19, true, 31), (20, true, 72), (22, true, 94), (23, true, 64), (25, true, 1), (27, true, 15), (28, true, 1), (29, true, 1), (30, true, 2), (31, true, 33), (32, true, 31), (34, true, 15), (36, true, 30), (37, true, 32), (38, true, 24), (39, true, 2), (40, true, 2), (43, true, 30), (44, true, 61), (46, true, 15), (48, true, 16), (50, true, 15), (51, true, 30), (52, true, 15), (54, true, 1), (55, true, 1), (56, true, 2), (58, true, 15), (60, true, 31), (61, true, 33), (62, true, 5), (63, true, 1), (64, true, 1), (65, true, 1), (66, true, 1), (67, true, 1), (68, true, 1), (69, true, 2), (70, true, 1), (71, true, 1), (72, true, 1), (73, true, 1), (74, true, 2), (75, true, 1), (76, true, 1), (77, true, 1), (78, true, 1), (79, true, 2), (80, true, 1), (81, true, 1), (82, true, 1), (83, true, 1), (84, true, 42), (85, true, 31), (86, true, 33), (87, true, 31), (88, true, 94), (89, false, 95)])
    (bcert := [(1188, false, 1), (1189, false, 1), (1192, false, 1), (1196, false, 1), (1197, false, 1), (1204, false, 1), (1220, false, 1), (1224, false, 1), (1252, false, 1), (1253, false, 1), (1256, false, 1), (1260, false, 1), (1261, false, 1), (1268, false, 1), (1284, false, 1), (1288, false, 1), (1316, false, 1), (1317, false, 1), (1320, false, 1), (1324, false, 1), (1325, false, 1), (1332, false, 1), (1348, false, 1), (1352, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t3_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t3_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t3_sparse9)
    (cert := [(0, true, 4), (1, true, 4), (4, true, 2), (6, true, 4), (7, true, 4), (10, true, 4), (13, true, 4), (15, true, 2), (21, true, 4), (22, true, 12), (24, true, 4), (26, true, 2), (31, true, 8), (32, true, 4), (33, true, 4), (34, true, 2), (35, true, 4), (38, true, 4), (41, true, 4), (42, true, 8), (45, true, 8), (47, true, 2), (48, true, 2), (49, true, 2), (51, true, 4), (53, true, 2), (57, true, 1), (59, true, 1), (60, true, 4), (61, true, 2), (62, true, 4), (86, true, 8), (87, true, 8), (88, true, 12), (90, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t3_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
