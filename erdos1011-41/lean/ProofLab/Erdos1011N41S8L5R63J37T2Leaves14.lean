import ProofLab.Erdos1011N41S8L5R63J37T2Sparse14

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse14)
    (cert := [(0, true, 32), (1, true, 16), (2, true, 8), (3, true, 4), (5, true, 8), (6, true, 8), (7, true, 8), (9, true, 4), (10, true, 4), (11, true, 4), (13, true, 4), (14, true, 24), (15, true, 144), (17, true, 8), (18, true, 16), (19, true, 4), (20, true, 24), (22, true, 3), (23, true, 8), (24, true, 16), (25, true, 16), (26, true, 29), (27, true, 16), (28, true, 8), (29, true, 24), (30, true, 16), (31, true, 3), (34, true, 24), (35, true, 24), (36, true, 28), (37, true, 12), (38, true, 4), (39, true, 4), (40, true, 3), (42, true, 1), (43, true, 2), (44, true, 11), (46, true, 16), (49, true, 24), (51, true, 16), (53, true, 3), (54, true, 1), (56, true, 24), (57, true, 24), (58, true, 8), (59, true, 24), (60, true, 8), (61, true, 16), (62, true, 8), (63, true, 16), (64, true, 16), (65, true, 24), (66, true, 16), (68, true, 16), (69, true, 24), (70, true, 16), (73, true, 24), (75, true, 8), (76, true, 16), (78, false, 28), (80, true, 16), (81, true, 24), (82, true, 28), (84, true, 24), (85, true, 32), (86, true, 4), (87, false, 3), (88, false, 148), (90, true, 45)])
    (bcert := [(1188, false, 24), (1189, false, 24), (1190, false, 24), (1192, false, 24), (1193, false, 24), (1196, false, 24), (1198, false, 24), (1204, false, 24), (1206, false, 24), (1208, false, 24), (1220, false, 24), (1221, false, 24), (1222, false, 24), (1224, false, 24), (1225, false, 24), (1228, false, 8), (1230, false, 8), (1236, false, 24), (1238, false, 24), (1240, false, 24)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse14_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse14)
    (cert := [(0, true, 18), (1, true, 4), (2, true, 2), (3, true, 12), (4, true, 2), (6, true, 2), (8, true, 2), (12, true, 12), (13, true, 4), (14, true, 2), (16, true, 28), (20, true, 4), (21, true, 6), (22, true, 2), (27, true, 32), (28, true, 14), (29, true, 2), (30, true, 4), (31, true, 2), (32, true, 26), (33, true, 4), (36, true, 6), (40, true, 2), (41, true, 2), (43, true, 2), (44, true, 4), (45, true, 4), (47, true, 2), (48, true, 2), (50, true, 4), (52, true, 2), (55, true, 1), (56, true, 18), (57, true, 18), (58, true, 2), (59, true, 8), (65, true, 4), (67, true, 2), (68, true, 4), (69, true, 4), (70, true, 4), (71, true, 2), (72, true, 4), (73, true, 4), (74, true, 2), (77, true, 2), (78, false, 28), (80, true, 32), (81, true, 2), (82, true, 4), (83, true, 4), (84, true, 10), (85, true, 16), (86, true, 2), (87, false, 14), (88, true, 28)])
    (bcert := [(1188, false, 4), (1189, false, 4), (1190, false, 4), (1192, false, 4), (1193, false, 4), (1196, false, 4), (1198, false, 4), (1204, false, 4), (1206, false, 4), (1208, false, 4), (1220, false, 4), (1221, false, 4), (1222, false, 2), (1224, false, 4), (1225, false, 4), (1236, false, 4), (1238, false, 2), (1240, false, 4), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1257, false, 4), (1260, false, 4), (1262, false, 4), (1268, false, 4), (1270, false, 4), (1272, false, 4), (1284, false, 4), (1285, false, 4), (1286, false, 2), (1288, false, 4), (1289, false, 4), (1300, false, 4), (1302, false, 2), (1304, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse14_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
