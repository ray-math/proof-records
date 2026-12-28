import ProofLab.Erdos1011N41S8L5R63J37T3Sparse16

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse16)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 1), (10, true, 1), (12, true, 1), (14, true, 1), (16, true, 2), (20, true, 9), (21, true, 1), (23, true, 1), (25, true, 1), (27, true, 2), (29, true, 2), (30, true, 1), (31, true, 6), (32, true, 2), (36, true, 5), (37, true, 1), (38, true, 1), (39, true, 1), (41, true, 2), (42, true, 5), (45, true, 2), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 2), (51, true, 2), (53, true, 2), (55, true, 4), (57, true, 1), (59, true, 1), (60, true, 1), (62, true, 2), (63, true, 2), (64, true, 2), (86, true, 5), (88, false, 9), (92, true, 2), (95, true, 9), (96, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse16_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse16)
    (cert := [(0, true, 49), (2, true, 80), (3, true, 56), (6, true, 25), (7, true, 3), (8, true, 20), (9, true, 7), (11, true, 25), (13, true, 7), (15, true, 25), (17, true, 10), (18, true, 10), (19, true, 7), (20, true, 376), (22, true, 25), (24, true, 4), (26, true, 25), (27, true, 57), (28, true, 25), (29, true, 75), (30, true, 57), (31, true, 66), (32, true, 53), (33, true, 7), (34, true, 10), (35, true, 7), (36, true, 77), (37, true, 63), (38, true, 66), (40, true, 25), (41, true, 75), (43, true, 63), (44, true, 7), (46, true, 67), (47, true, 64), (50, true, 25), (51, true, 75), (52, true, 25), (53, true, 25), (54, true, 25), (55, true, 128), (56, true, 19), (57, true, 16), (58, true, 10), (59, true, 32), (61, true, 25), (62, true, 70), (63, true, 70), (64, true, 50), (65, true, 10), (66, true, 7), (67, true, 3), (68, true, 10), (69, true, 10), (70, true, 7), (71, true, 4), (72, true, 7), (73, true, 10), (74, true, 7), (75, true, 7), (76, true, 3), (77, true, 10), (78, true, 10), (79, true, 7), (80, true, 7), (81, true, 10), (82, true, 3), (83, true, 4), (84, true, 3), (85, true, 3), (86, true, 77), (87, false, 25), (88, false, 376), (90, false, 25), (92, true, 57), (93, true, 81), (94, true, 79), (95, true, 176), (96, true, 13), (97, false, 78)])
    (bcert := [(1188, false, 10), (1189, false, 10), (1190, false, 10), (1192, false, 10), (1193, false, 4), (1196, false, 10), (1198, false, 10), (1204, false, 10), (1206, false, 10), (1208, false, 3), (1220, false, 10), (1252, false, 10), (1253, false, 10), (1254, false, 10), (1256, false, 10), (1257, false, 4), (1260, false, 10), (1262, false, 10), (1268, false, 10), (1270, false, 10), (1284, false, 10), (1285, false, 3), (1288, false, 3), (1316, false, 10), (1317, false, 7), (1318, false, 10), (1320, false, 7), (1321, false, 1), (1324, false, 10), (1326, false, 10), (1332, false, 10), (1334, false, 10), (1348, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse16_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
