import ProofLab.Erdos1011N41S8L5R63J37T2Sparse18

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf36 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse18)
    (cert := [(0, true, 6), (1, true, 2), (2, true, 4), (4, true, 4), (7, true, 2), (9, true, 2), (10, true, 2), (13, true, 2), (15, true, 2), (17, true, 2), (21, true, 2), (22, true, 10), (23, true, 2), (25, true, 6), (26, true, 4), (27, true, 2), (29, true, 60), (30, true, 2), (32, true, 2), (33, true, 4), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 6), (41, true, 8), (42, true, 8), (43, true, 8), (44, true, 2), (45, true, 4), (46, true, 2), (47, true, 4), (48, true, 4), (50, true, 6), (51, true, 8), (52, true, 2), (54, true, 4), (55, true, 6), (56, true, 6), (57, true, 8), (58, true, 1), (59, true, 8), (60, true, 4), (61, true, 2), (62, true, 10), (64, true, 2), (65, true, 2), (66, true, 2), (67, true, 2), (68, true, 4), (70, true, 4), (71, true, 2), (72, true, 2), (74, true, 4), (75, true, 6), (76, true, 6), (77, true, 6), (78, true, 4), (79, true, 6), (81, true, 4), (82, true, 2), (84, true, 22), (85, false, 2), (86, false, 4), (87, false, 10), (88, false, 60), (90, false, 2), (91, true, 12)])
    (bcert := [(1188, false, 6), (1189, false, 6), (1190, false, 6), (1192, false, 6), (1193, false, 4), (1196, false, 6), (1197, false, 6), (1198, false, 6), (1204, false, 6), (1206, false, 6), (1208, false, 2), (1220, false, 6), (1221, false, 6), (1222, false, 2), (1224, false, 4), (1225, false, 4), (1228, false, 6), (1229, false, 6), (1230, false, 2), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1257, false, 2), (1260, false, 4), (1261, false, 4), (1262, false, 4), (1268, false, 4), (1270, false, 4), (1284, false, 4), (1285, false, 4), (1288, false, 2), (1289, false, 2), (1292, false, 4), (1293, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse18_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf37 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse18)
    (cert := [(0, true, 18), (1, true, 8), (2, true, 10), (3, true, 10), (4, true, 4), (5, true, 2), (6, true, 2), (8, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (16, true, 2), (18, true, 12), (19, true, 12), (20, true, 10), (21, true, 6), (22, true, 32), (23, true, 2), (24, true, 2), (28, true, 4), (29, true, 52), (30, true, 2), (31, true, 2), (33, true, 4), (34, true, 4), (35, true, 4), (36, true, 4), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 6), (41, true, 10), (42, true, 10), (43, true, 10), (44, true, 2), (45, true, 6), (46, true, 2), (47, true, 6), (49, true, 4), (51, true, 8), (53, true, 4), (55, true, 6), (56, true, 6), (57, true, 8), (58, true, 1), (59, true, 16), (60, true, 20), (61, true, 2), (62, true, 8), (63, true, 4), (64, true, 4), (65, true, 4), (66, true, 4), (67, true, 2), (68, true, 6), (69, true, 2), (72, true, 2), (73, true, 2), (75, true, 6), (76, true, 6), (77, true, 6), (78, true, 2), (79, true, 6), (80, true, 6), (83, true, 2), (84, true, 28), (85, false, 6), (86, false, 14), (87, false, 32), (88, false, 52), (89, true, 2), (90, true, 22)])
    (bcert := [(1188, false, 6), (1189, false, 6), (1190, false, 6), (1192, false, 6), (1193, false, 4), (1196, false, 6), (1197, false, 6), (1198, false, 6), (1204, false, 6), (1206, false, 6), (1220, false, 6), (1221, false, 4), (1222, false, 6), (1224, false, 6), (1225, false, 4), (1228, false, 6), (1229, false, 4), (1230, false, 6), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1261, false, 2), (1262, false, 2), (1268, false, 2), (1270, false, 2), (1284, false, 2), (1286, false, 2), (1288, false, 2), (1292, false, 2), (1294, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse18_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
