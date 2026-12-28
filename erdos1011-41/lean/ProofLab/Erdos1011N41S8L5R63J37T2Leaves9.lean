import ProofLab.Erdos1011N41S8L5R63J37T2Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse9)
    (cert := [(0, true, 64), (2, true, 64), (3, true, 24), (4, true, 42), (6, true, 38), (7, true, 4), (9, true, 18), (10, true, 4), (11, true, 42), (12, true, 42), (13, true, 42), (14, true, 42), (15, true, 42), (16, true, 14), (18, true, 42), (19, true, 384), (21, true, 42), (23, true, 42), (24, true, 42), (26, true, 42), (28, true, 42), (29, true, 14), (31, true, 66), (33, true, 84), (34, true, 14), (35, true, 42), (36, true, 22), (38, true, 84), (39, true, 22), (40, true, 22), (41, true, 40), (43, true, 84), (44, true, 14), (47, true, 22), (50, true, 14), (52, true, 28), (53, true, 28), (54, true, 22), (55, true, 20), (56, true, 16), (57, true, 22), (60, true, 22), (61, true, 14), (62, true, 7), (63, true, 14), (64, true, 64), (65, true, 64), (66, true, 42), (67, true, 44), (70, true, 22), (72, true, 22), (73, true, 22), (74, true, 22), (75, true, 22), (76, true, 22), (77, true, 22), (78, true, 22), (79, true, 22), (82, false, 126), (83, true, 42), (84, true, 66), (85, true, 42), (87, false, 426)])
    (bcert := [(1188, false, 22), (1189, false, 22), (1190, false, 22), (1192, false, 22), (1193, false, 22), (1196, false, 22), (1198, false, 22), (1204, false, 22), (1206, false, 22), (1208, false, 22), (1220, false, 22), (1221, false, 22), (1224, false, 22), (1225, false, 22), (1236, false, 22), (1240, false, 22), (1252, false, 22), (1253, false, 22), (1254, false, 22), (1256, false, 22), (1257, false, 22), (1260, false, 22), (1262, false, 22), (1268, false, 22), (1270, false, 22), (1272, false, 22), (1284, false, 22), (1285, false, 22), (1288, false, 22), (1289, false, 22), (1300, false, 22), (1304, false, 22)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse9)
    (cert := [(0, true, 26), (1, true, 2), (2, true, 34), (4, true, 10), (5, true, 2), (6, true, 2), (8, true, 32), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (17, true, 8), (18, true, 10), (20, true, 82), (21, true, 2), (22, true, 72), (25, true, 2), (26, true, 2), (27, true, 80), (30, true, 8), (31, true, 28), (32, true, 4), (37, true, 18), (39, true, 24), (40, true, 104), (42, true, 6), (45, true, 2), (46, true, 2), (48, true, 4), (49, true, 10), (51, true, 2), (54, true, 18), (56, true, 18), (58, true, 18), (59, true, 26), (63, true, 1), (64, true, 34), (65, true, 26), (66, true, 2), (67, true, 42), (68, true, 8), (69, true, 8), (70, true, 18), (71, true, 2), (72, true, 18), (73, true, 18), (74, true, 18), (75, true, 18), (76, true, 26), (77, true, 18), (78, true, 18), (79, true, 24), (80, true, 2), (81, true, 6), (82, false, 4), (83, true, 10), (84, true, 28), (85, true, 2), (86, true, 124), (87, true, 80), (88, false, 82), (89, false, 4), (90, false, 74)])
    (bcert := [(1188, false, 24), (1189, false, 24), (1190, false, 24), (1192, false, 24), (1193, false, 18), (1196, false, 24), (1198, false, 24), (1204, false, 24), (1206, false, 22), (1208, false, 24), (1220, false, 24), (1221, false, 24), (1224, false, 18), (1225, false, 18), (1236, false, 18), (1240, false, 18), (1252, false, 24), (1253, false, 24), (1254, false, 24), (1256, false, 24), (1257, false, 24), (1260, false, 24), (1262, false, 24), (1268, false, 24), (1270, false, 16), (1272, false, 24), (1284, false, 24), (1285, false, 24), (1288, false, 24), (1289, false, 24), (1300, false, 24), (1304, false, 24), (1316, false, 6), (1317, false, 6), (1318, false, 6), (1324, false, 6), (1326, false, 6), (1348, false, 6), (1349, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
