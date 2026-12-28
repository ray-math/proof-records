import ProofLab.Erdos1011N41S8L5R63J37T2Sparse23

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf46 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse23)
    (cert := [(0, true, 18), (1, true, 12), (2, true, 24), (3, true, 26), (5, true, 26), (6, true, 6), (7, true, 4), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 2), (13, true, 2), (14, true, 6), (15, true, 2), (16, true, 2), (18, true, 18), (19, true, 18), (20, true, 12), (21, true, 58), (22, true, 2), (23, true, 6), (24, true, 6), (25, true, 2), (26, true, 2), (27, true, 118), (30, true, 12), (33, true, 8), (35, true, 26), (36, true, 24), (37, true, 24), (38, true, 26), (40, true, 4), (43, true, 4), (45, true, 12), (47, true, 20), (48, true, 32), (50, true, 8), (53, true, 14), (54, true, 14), (55, true, 16), (56, true, 2), (58, true, 1), (59, true, 32), (60, true, 24), (61, true, 6), (62, true, 28), (63, true, 6), (64, true, 6), (65, true, 6), (66, true, 6), (68, true, 20), (70, true, 6), (72, true, 14), (73, true, 20), (75, true, 6), (77, true, 14), (78, true, 14), (79, true, 14), (80, true, 14), (81, true, 14), (83, true, 14), (84, true, 6), (85, true, 66), (86, false, 58), (87, false, 24), (88, true, 6), (89, false, 118), (90, false, 8), (91, true, 36)])
    (bcert := [(1188, false, 14), (1189, false, 14), (1190, false, 14), (1192, false, 14), (1196, false, 14), (1197, false, 14), (1198, false, 14), (1204, false, 14), (1206, false, 14), (1208, false, 14), (1220, false, 14), (1221, false, 8), (1222, false, 14), (1228, false, 14), (1229, false, 8), (1230, false, 14), (1252, false, 14), (1253, false, 14), (1254, false, 14), (1256, false, 14), (1260, false, 14), (1261, false, 14), (1262, false, 14), (1268, false, 14), (1270, false, 14), (1272, false, 14), (1284, false, 14), (1285, false, 8), (1286, false, 14), (1292, false, 14), (1293, false, 8), (1294, false, 14)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse23_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf47 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse23)
    (cert := [(0, true, 16), (1, true, 2), (2, true, 8), (3, true, 20), (4, true, 2), (5, true, 8), (6, true, 4), (8, true, 2), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 4), (14, true, 2), (17, true, 2), (19, true, 2), (21, true, 34), (23, true, 4), (24, true, 2), (27, true, 106), (28, true, 2), (29, true, 2), (30, true, 6), (31, true, 4), (32, true, 2), (33, true, 4), (34, true, 2), (35, true, 10), (36, true, 8), (37, true, 8), (38, true, 20), (39, true, 12), (41, true, 16), (42, true, 16), (44, true, 2), (45, true, 10), (46, true, 12), (47, true, 6), (48, true, 14), (49, true, 12), (51, true, 18), (52, true, 12), (54, true, 12), (55, true, 2), (57, true, 1), (58, true, 1), (59, true, 16), (60, true, 18), (61, true, 4), (62, true, 28), (67, true, 4), (68, true, 4), (69, true, 12), (70, true, 4), (71, true, 12), (73, true, 4), (74, true, 12), (75, true, 16), (76, true, 12), (78, true, 12), (80, true, 12), (81, true, 16), (82, true, 12), (84, true, 4), (85, true, 32), (86, false, 34), (87, false, 6), (88, true, 4), (89, false, 106), (90, true, 28)])
    (bcert := [(1188, false, 16), (1189, false, 16), (1190, false, 16), (1192, false, 16), (1193, false, 12), (1196, false, 16), (1197, false, 4), (1198, false, 16), (1204, false, 16), (1206, false, 16), (1208, false, 16), (1220, false, 16), (1221, false, 12), (1222, false, 4), (1224, false, 16), (1225, false, 12), (1228, false, 4), (1230, false, 4), (1236, false, 16), (1238, false, 4), (1240, false, 16), (1252, false, 12), (1253, false, 12), (1254, false, 12), (1256, false, 12), (1257, false, 8), (1260, false, 12), (1262, false, 12), (1268, false, 12), (1270, false, 12), (1272, false, 12), (1284, false, 12), (1285, false, 8), (1288, false, 12), (1289, false, 8), (1300, false, 12), (1304, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse23_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
