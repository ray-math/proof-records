import ProofLab.Erdos1011N41S8L5R63J37T2Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse10)
    (cert := [(0, true, 12), (1, true, 2), (2, true, 14), (3, true, 4), (4, true, 2), (5, true, 2), (6, true, 12), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 2), (11, true, 2), (12, true, 28), (13, true, 2), (14, true, 39), (15, true, 1), (16, true, 26), (17, true, 2), (18, true, 47), (19, true, 1), (20, true, 2), (21, true, 35), (22, true, 8), (25, true, 11), (26, true, 37), (27, true, 2), (28, true, 2), (29, true, 4), (30, true, 2), (31, true, 2), (32, true, 8), (33, true, 8), (34, true, 8), (35, true, 10), (36, true, 1), (37, true, 14), (38, true, 12), (39, true, 2), (40, true, 18), (41, true, 2), (42, true, 2), (43, true, 8), (44, true, 8), (45, true, 8), (46, true, 8), (47, true, 8), (48, true, 10), (49, true, 8), (50, true, 8), (51, true, 10), (52, true, 2), (53, false, 38), (54, true, 2), (55, true, 47), (56, true, 2), (57, true, 45), (58, true, 27), (59, false, 26), (60, false, 2), (61, true, 38)])
    (bcert := [(1188, false, 10), (1189, false, 10), (1190, false, 10), (1192, false, 10), (1193, false, 10), (1196, false, 10), (1198, false, 10), (1204, false, 10), (1206, false, 8), (1208, false, 10), (1220, false, 10), (1221, false, 10), (1224, false, 10), (1225, false, 10), (1236, false, 10), (1240, false, 10), (1252, false, 10), (1253, false, 10), (1254, false, 10), (1256, false, 10), (1257, false, 8), (1260, false, 10), (1262, false, 10), (1268, false, 10), (1270, false, 10), (1272, false, 10), (1284, false, 10), (1285, false, 10), (1288, false, 8), (1289, false, 8), (1300, false, 8), (1304, false, 8), (1316, false, 2), (1317, false, 2), (1318, false, 2), (1324, false, 2), (1326, false, 2), (1348, false, 2), (1349, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse10)
    (cert := [(18, true, 1), (21, true, 1), (23, true, 1), (24, true, 1), (53, false, 1), (55, true, 1), (60, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
