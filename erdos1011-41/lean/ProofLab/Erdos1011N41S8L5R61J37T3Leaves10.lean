import ProofLab.Erdos1011N41S8L5R61J37T3Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t3_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t3_sparse10)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (5, true, 2), (9, true, 2), (12, true, 6), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (19, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (36, true, 2), (38, true, 2), (41, true, 1), (44, true, 2), (45, true, 2), (46, true, 2), (62, true, 2), (64, true, 2), (65, true, 4), (67, true, 6), (68, true, 2), (69, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t3_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t3_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t3_sparse10)
    (cert := [(0, true, 254), (1, true, 238), (2, true, 8), (3, true, 238), (4, true, 8), (5, true, 238), (6, true, 8), (7, true, 8), (8, true, 16), (9, true, 78), (10, true, 16), (11, true, 16), (13, true, 238), (14, true, 246), (15, true, 246), (16, true, 238), (17, true, 246), (18, true, 16), (20, true, 78), (21, true, 16), (22, true, 16), (23, true, 254), (24, true, 238), (25, true, 238), (26, true, 78), (28, true, 238), (29, true, 246), (30, true, 238), (31, true, 78), (32, true, 94), (34, true, 78), (35, true, 74), (37, true, 82), (38, true, 160), (39, true, 16), (40, true, 16), (42, true, 78), (43, true, 41), (44, true, 254), (45, true, 254), (46, true, 238), (47, true, 8), (48, true, 8), (49, true, 8), (50, true, 16), (51, true, 16), (52, true, 16), (53, true, 16), (54, true, 16), (55, true, 16), (56, true, 16), (57, true, 16), (58, true, 16), (59, true, 8), (60, true, 8), (61, true, 8), (62, true, 246), (64, true, 254), (65, true, 476), (67, true, 730), (68, true, 246), (69, true, 238)])
    (bcert := [(1188, false, 8), (1189, false, 8), (1192, false, 8), (1193, false, 8), (1196, false, 8), (1204, false, 8), (1220, false, 8), (1221, false, 8), (1224, false, 8), (1225, false, 8), (1252, false, 8), (1253, false, 8), (1256, false, 8), (1257, false, 8), (1260, false, 8), (1268, false, 8), (1284, false, 8), (1285, false, 8), (1288, false, 8), (1289, false, 8), (1316, false, 8), (1317, false, 8), (1320, false, 8), (1321, false, 8), (1324, false, 8), (1332, false, 8), (1348, false, 8), (1349, false, 8), (1352, false, 8), (1353, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t3_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
