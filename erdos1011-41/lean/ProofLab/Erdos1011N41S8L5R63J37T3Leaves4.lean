import ProofLab.Erdos1011N41S8L5R63J37T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse4)
    (cert := [(9, true, 1), (10, true, 1), (11, true, 1), (48, true, 1), (75, false, 1), (77, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(1193, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(1193, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse4)
    (cert := [(0, true, 53), (1, true, 69), (2, true, 53), (3, true, 10), (4, true, 53), (5, true, 5), (6, true, 22), (7, true, 5), (8, true, 5), (9, true, 22), (12, true, 22), (13, true, 141), (14, true, 5), (15, true, 5), (16, true, 31), (17, true, 105), (18, true, 63), (19, true, 383), (20, true, 10), (21, true, 31), (22, true, 31), (23, true, 31), (24, true, 42), (25, true, 42), (26, true, 15), (27, true, 10), (28, true, 9), (29, true, 6), (30, true, 31), (31, true, 2), (32, true, 8), (33, true, 15), (34, true, 10), (35, true, 11), (36, true, 10), (37, true, 31), (38, true, 10), (39, true, 20), (40, true, 31), (41, true, 36), (42, true, 31), (43, true, 11), (44, true, 42), (45, true, 16), (46, true, 5), (47, true, 53), (48, true, 75), (49, true, 31), (50, true, 22), (51, true, 22), (52, true, 31), (53, true, 31), (54, true, 31), (55, true, 31), (56, true, 31), (57, true, 42), (58, true, 31), (59, true, 11), (60, true, 31), (61, true, 31), (62, true, 31), (63, true, 31), (64, true, 11), (65, true, 42), (66, true, 11), (67, true, 20), (68, true, 11), (69, true, 11), (70, true, 31), (71, true, 42), (73, false, 141), (74, false, 63), (75, false, 22), (76, true, 100), (77, false, 31), (78, false, 383), (79, false, 10), (80, false, 53)])
    (bcert := [(1188, false, 31), (1189, false, 31), (1190, false, 31), (1192, false, 31), (1196, false, 31), (1198, false, 31), (1204, false, 31), (1206, false, 31), (1208, false, 9), (1220, false, 31), (1221, false, 31), (1224, false, 31), (1225, false, 31), (1236, false, 9), (1240, false, 9), (1252, false, 11), (1253, false, 11), (1254, false, 11), (1256, false, 11), (1257, false, 11), (1260, false, 11), (1262, false, 11), (1268, false, 11), (1270, false, 11), (1284, false, 11), (1285, false, 11), (1288, false, 11), (1289, false, 11), (1316, false, 11), (1318, false, 11), (1324, false, 11), (1326, false, 11), (1332, false, 11), (1334, false, 11)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
