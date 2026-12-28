import ProofLab.Erdos1011N41S8L5R63J37T2Sparse11

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse11)
    (cert := [(0, true, 8), (1, true, 4), (2, true, 2), (3, true, 4), (5, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 16), (13, true, 2), (14, true, 38), (16, true, 4), (17, true, 6), (18, true, 6), (19, true, 2), (20, true, 4), (21, true, 4), (22, true, 4), (23, true, 22), (24, true, 14), (25, true, 2), (26, true, 2), (28, true, 6), (29, true, 8), (30, true, 8), (31, true, 2), (32, true, 2), (34, true, 4), (35, true, 6), (36, true, 6), (37, true, 6), (38, true, 2), (39, true, 1), (40, true, 8), (41, true, 8), (42, true, 2), (43, true, 8), (44, true, 4), (45, true, 4), (46, true, 4), (47, true, 4), (48, true, 6), (49, true, 2), (50, true, 6), (51, true, 6), (52, true, 6), (53, true, 2), (54, true, 2), (55, true, 6), (56, true, 2), (57, true, 4), (58, false, 2), (59, true, 16), (60, true, 22), (61, true, 2), (62, true, 14), (64, true, 12), (65, false, 14), (66, false, 2), (67, false, 38)])
    (bcert := [(1188, false, 6), (1189, false, 6), (1190, false, 6), (1192, false, 6), (1193, false, 6), (1196, false, 6), (1198, false, 6), (1204, false, 6), (1206, false, 6), (1208, false, 6), (1220, false, 6), (1221, false, 6), (1222, false, 4), (1224, false, 6), (1225, false, 6), (1236, false, 6), (1238, false, 4), (1240, false, 6), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1257, false, 2), (1260, false, 2), (1262, false, 2), (1268, false, 2), (1270, false, 2), (1272, false, 2), (1284, false, 2), (1285, false, 2), (1288, false, 2), (1289, false, 2), (1300, false, 2), (1304, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(326, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse11)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (11, true, 2), (12, true, 12), (13, true, 2), (15, true, 4), (17, true, 2), (18, true, 2), (19, true, 2), (23, true, 14), (24, true, 10), (25, true, 2), (26, true, 2), (27, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (33, true, 2), (34, true, 4), (39, true, 1), (40, true, 2), (42, true, 2), (58, false, 4), (59, true, 12), (60, true, 14), (61, true, 2), (62, true, 2), (64, true, 4), (65, false, 10), (67, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
