import ProofLab.Erdos1011N41S8L5R63J37T3Sparse28

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf56 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse28)
    (cert := [(0, true, 12), (3, true, 1), (4, true, 13), (7, true, 10), (8, true, 6), (9, true, 8), (10, true, 4), (11, true, 2), (12, true, 4), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 3), (22, true, 1), (23, true, 3), (24, true, 3), (25, true, 3), (26, true, 65), (27, true, 3), (28, true, 6), (29, true, 3), (30, true, 3), (31, true, 3), (32, true, 9), (33, true, 13), (34, true, 50), (35, true, 3), (36, true, 2), (37, true, 9), (38, true, 4), (39, true, 57), (41, true, 9), (42, true, 2), (43, true, 12), (45, true, 9), (47, true, 1), (48, true, 5), (49, true, 44), (54, true, 6), (55, true, 3), (56, true, 2), (57, true, 12), (58, true, 4), (59, true, 4), (60, true, 18), (62, true, 9), (63, true, 3), (64, true, 3), (65, true, 8), (67, true, 2), (68, true, 1), (69, true, 12), (70, true, 14), (71, true, 6), (72, true, 1), (73, true, 3), (74, true, 3), (75, true, 3), (76, true, 3), (77, true, 3), (78, true, 3), (79, true, 3), (80, true, 3), (81, true, 3), (82, true, 3), (83, true, 3), (84, true, 3), (85, true, 3), (86, true, 3), (87, true, 3), (88, true, 3), (89, true, 3), (90, true, 57), (91, false, 2), (92, false, 65), (93, true, 72), (94, false, 2), (95, false, 9), (96, true, 6), (97, false, 53)])
    (bcert := [(1188, false, 3), (1189, false, 3), (1190, false, 3), (1192, false, 3), (1196, false, 3), (1197, false, 3), (1198, false, 3), (1204, false, 3), (1206, false, 3), (1220, false, 3), (1224, false, 3), (1228, false, 3), (1252, false, 3), (1253, false, 3), (1254, false, 3), (1256, false, 3), (1260, false, 3), (1262, false, 3), (1268, false, 3), (1270, false, 3), (1284, false, 3), (1286, false, 3), (1288, false, 3), (1316, false, 3), (1318, false, 3), (1324, false, 3), (1326, false, 3), (1332, false, 3), (1334, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse28_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf57 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse28)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 1), (4, true, 2), (5, true, 3), (6, true, 2), (7, true, 2), (8, true, 2), (15, true, 1), (17, true, 1), (18, true, 1), (21, true, 1), (26, true, 8), (27, true, 1), (28, true, 2), (30, true, 1), (31, true, 1), (32, true, 2), (33, true, 11), (37, true, 2), (39, true, 10), (40, true, 10), (43, true, 2), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 2), (50, true, 1), (51, true, 1), (52, true, 1), (53, true, 2), (57, true, 2), (59, true, 2), (60, true, 4), (61, true, 1), (66, true, 1), (68, true, 1), (69, true, 2), (70, true, 3), (71, true, 1), (90, true, 10), (92, false, 8), (93, true, 13), (94, false, 1), (95, false, 2), (96, true, 2), (99, false, 13)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse28_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
