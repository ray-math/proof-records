import ProofLab.Erdos1011N41S8L5R63J37T2Sparse26

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf52 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse26)
    (cert := [(0, true, 1), (1, true, 1), (5, true, 1), (9, true, 1), (13, true, 8), (15, true, 1), (16, true, 1), (18, true, 1), (19, true, 1), (20, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 2), (26, true, 1), (30, true, 1), (36, true, 1), (38, true, 1), (40, true, 1), (42, true, 1), (43, true, 1), (45, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (52, true, 1), (55, true, 1), (56, true, 1), (57, true, 1), (59, true, 1), (60, true, 1), (69, true, 2), (70, true, 4), (71, false, 1), (72, true, 1), (74, false, 8)])
    (bcert := [(1188, false, 1), (1189, false, 1), (1190, false, 1), (1192, false, 1), (1193, false, 1), (1196, false, 1), (1197, false, 1), (1198, false, 1), (1204, false, 1), (1206, false, 1), (1220, false, 1), (1221, false, 1), (1222, false, 1), (1224, false, 1), (1225, false, 1), (1228, false, 1), (1229, false, 1), (1230, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse26_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf53 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse26)
    (cert := [(0, true, 6), (1, true, 10), (2, true, 2), (3, true, 6), (4, true, 2), (5, true, 6), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 6), (10, true, 2), (11, true, 12), (12, true, 2), (14, true, 4), (16, true, 14), (17, true, 2), (18, true, 8), (19, true, 16), (21, true, 2), (24, true, 8), (25, true, 22), (26, true, 8), (27, true, 4), (28, true, 2), (29, true, 2), (31, true, 2), (32, true, 2), (33, true, 6), (34, true, 2), (35, true, 2), (37, true, 4), (39, true, 2), (41, true, 1), (42, true, 8), (43, true, 8), (44, true, 2), (45, true, 6), (46, true, 2), (49, true, 2), (51, true, 2), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 4), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (65, false, 12), (66, false, 2), (67, true, 2), (69, true, 24), (70, true, 36), (71, false, 14), (72, true, 8), (73, true, 4), (74, true, 4)])
    (bcert := [(1188, false, 4), (1189, false, 4), (1190, false, 4), (1192, false, 4), (1196, false, 4), (1197, false, 2), (1198, false, 4), (1204, false, 4), (1206, false, 4), (1208, false, 2), (1220, false, 4), (1221, false, 2), (1222, false, 2), (1224, false, 2), (1228, false, 2), (1230, false, 2), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1261, false, 2), (1262, false, 4), (1268, false, 4), (1270, false, 4), (1272, false, 2), (1284, false, 4), (1285, false, 2), (1286, false, 2), (1288, false, 2), (1292, false, 2), (1294, false, 2), (1316, false, 2), (1317, false, 2), (1318, false, 2), (1320, false, 2), (1324, false, 2), (1326, false, 2), (1332, false, 2), (1334, false, 2), (1348, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse26_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
