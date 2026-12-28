import ProofLab.Erdos1011N41S8L5R63J37T3Sparse64

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf128 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse64)
    (cert := [(0, true, 43), (1, true, 30), (4, true, 24), (5, true, 24), (6, true, 6), (8, true, 13), (10, true, 2), (11, true, 2), (12, true, 11), (13, true, 11), (14, true, 8), (15, true, 9), (16, true, 11), (18, true, 33), (19, true, 41), (20, true, 8), (21, true, 9), (22, true, 2), (24, true, 11), (25, true, 33), (26, true, 105), (29, true, 8), (30, true, 9), (31, true, 11), (32, true, 15), (33, true, 9), (34, true, 41), (37, true, 8), (38, true, 11), (41, true, 42), (42, true, 35), (43, true, 13), (45, true, 15), (46, true, 15), (47, true, 3), (49, true, 33), (51, true, 8), (53, true, 31), (54, true, 21), (55, true, 12), (56, true, 22), (58, true, 22), (61, true, 8), (62, true, 11), (64, true, 11), (65, true, 37), (66, true, 35), (67, true, 22), (68, true, 6), (69, true, 9), (71, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 42), (86, true, 48), (87, true, 33), (90, true, 41), (91, false, 116), (92, true, 24), (93, true, 74)])
    (bcert := [(1188, false, 2), (1189, false, 2), (1190, false, 2), (1192, false, 2), (1193, false, 2), (1196, false, 2), (1204, false, 2), (1208, false, 2), (1220, false, 2), (1222, false, 2), (1236, false, 2), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1257, false, 2), (1260, false, 2), (1268, false, 2), (1272, false, 2), (1284, false, 2), (1286, false, 2), (1300, false, 2), (1316, false, 2), (1317, false, 2), (1318, false, 2), (1320, false, 2), (1321, false, 2), (1324, false, 2), (1332, false, 2), (1336, false, 2), (1348, false, 2), (1350, false, 2), (1364, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse64_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf129 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse64)
    (cert := [(0, true, 20), (1, true, 27), (2, true, 16), (3, true, 11), (4, true, 23), (5, true, 20), (7, true, 4), (9, true, 7), (12, true, 8), (13, true, 8), (14, true, 4), (16, true, 8), (17, true, 7), (20, true, 4), (23, true, 7), (24, true, 95), (25, true, 16), (27, true, 16), (28, true, 4), (31, true, 8), (32, true, 7), (34, true, 43), (35, true, 16), (36, true, 4), (39, true, 2), (40, true, 5), (41, true, 106), (42, true, 23), (43, true, 23), (44, true, 79), (48, true, 8), (49, true, 16), (50, true, 4), (52, true, 16), (54, true, 12), (55, true, 12), (57, true, 23), (59, true, 16), (60, true, 4), (63, true, 7), (64, true, 8), (65, true, 23), (66, true, 16), (67, true, 16), (68, true, 4), (70, true, 7), (85, true, 106), (86, true, 46), (87, true, 16), (88, false, 16), (89, true, 87), (90, true, 43), (91, true, 8), (92, false, 103)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse64_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
