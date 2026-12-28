import ProofLab.Erdos1011N41S8L5R63J37T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse7)
    (cert := [(0, true, 8), (2, true, 6), (3, true, 8), (4, true, 6), (5, true, 6), (6, true, 30), (7, true, 6), (8, true, 1), (10, true, 2), (11, true, 3), (12, true, 3), (14, true, 3), (16, true, 6), (17, true, 6), (18, true, 3), (19, true, 57), (22, true, 3), (24, true, 3), (26, true, 6), (28, true, 32), (29, true, 3), (30, true, 3), (31, true, 3), (33, true, 6), (34, true, 27), (35, true, 2), (36, true, 6), (39, true, 4), (40, true, 5), (41, true, 6), (45, true, 6), (46, true, 2), (48, true, 6), (52, true, 12), (54, true, 2), (56, true, 5), (57, true, 2), (59, true, 2), (61, true, 3), (65, true, 3), (66, true, 8), (67, true, 8), (68, true, 6), (69, true, 4), (70, true, 2), (74, true, 2), (75, true, 2), (76, true, 2), (77, true, 2), (79, true, 2), (81, true, 2), (82, true, 2), (84, true, 2), (85, false, 36), (86, true, 6), (87, true, 32), (88, false, 57)])
    (bcert := [(1188, false, 2), (1189, false, 2), (1190, false, 2), (1192, false, 2), (1193, false, 2), (1196, false, 2), (1198, false, 2), (1204, false, 2), (1206, false, 2), (1208, false, 2), (1220, false, 2), (1221, false, 2), (1224, false, 2), (1225, false, 2), (1236, false, 2), (1240, false, 2), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1257, false, 2), (1260, false, 2), (1262, false, 2), (1268, false, 2), (1270, false, 2), (1272, false, 2), (1284, false, 2), (1285, false, 2), (1288, false, 2), (1289, false, 2), (1300, false, 2), (1304, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse7)
    (cert := [(0, true, 18), (1, true, 2), (3, true, 20), (4, true, 10), (7, true, 10), (9, true, 88), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (17, true, 20), (18, true, 10), (20, true, 20), (21, true, 108), (23, true, 10), (24, true, 10), (25, true, 10), (27, true, 8), (28, true, 88), (29, true, 10), (31, true, 10), (32, true, 8), (37, true, 20), (38, true, 88), (42, true, 30), (43, true, 10), (44, true, 8), (47, true, 2), (49, true, 2), (50, true, 4), (51, true, 10), (53, true, 8), (55, true, 8), (58, true, 10), (60, true, 10), (62, true, 18), (63, true, 3), (64, true, 2), (66, true, 20), (67, true, 20), (68, true, 10), (69, true, 20), (71, true, 10), (72, true, 10), (73, true, 10), (78, true, 10), (79, true, 10), (80, true, 10), (81, true, 10), (82, true, 10), (83, true, 10), (85, false, 20), (86, true, 20), (87, true, 88), (88, true, 20), (89, false, 118), (90, false, 118), (91, false, 8)])
    (bcert := [(1188, false, 10), (1189, false, 10), (1190, false, 10), (1192, false, 10), (1193, false, 10), (1196, false, 10), (1197, false, 10), (1198, false, 10), (1204, false, 10), (1206, false, 10), (1220, false, 10), (1221, false, 10), (1222, false, 10), (1224, false, 10), (1225, false, 10), (1228, false, 10), (1229, false, 10), (1230, false, 10), (1252, false, 10), (1253, false, 10), (1254, false, 10), (1256, false, 10), (1257, false, 10), (1260, false, 10), (1261, false, 10), (1262, false, 10), (1268, false, 10), (1272, false, 10), (1284, false, 10), (1285, false, 10), (1286, false, 10), (1288, false, 10), (1289, false, 10), (1292, false, 10), (1293, false, 10), (1294, false, 10), (1300, false, 10), (1304, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
