import ProofLab.Erdos1011N41S8L5R63J37T2Sparse22

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf44 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse22)
    (cert := [(0, true, 22), (1, true, 22), (2, true, 28), (3, true, 12), (7, true, 6), (8, true, 4), (11, true, 12), (17, true, 6), (18, true, 18), (19, true, 18), (20, true, 28), (21, true, 18), (22, true, 28), (24, true, 88), (29, true, 10), (31, true, 18), (34, true, 6), (36, true, 10), (39, true, 6), (42, true, 12), (43, true, 28), (44, true, 28), (45, true, 28), (48, true, 6), (51, true, 16), (53, true, 12), (55, true, 6), (57, true, 18), (59, true, 6), (61, true, 4), (63, true, 2), (64, true, 2), (66, true, 16), (70, true, 3), (71, true, 10), (72, true, 16), (73, true, 6), (74, true, 22), (76, true, 10), (78, true, 10), (79, true, 6), (80, true, 16), (81, true, 6), (83, true, 6), (84, true, 6), (85, true, 4), (86, true, 4), (87, true, 16), (88, true, 6), (89, true, 16), (90, true, 4), (91, true, 12), (93, true, 6), (94, true, 78), (95, false, 28), (96, false, 6), (97, false, 88), (98, true, 18), (99, true, 6), (100, true, 18), (101, true, 64)])
    (bcert := [(1188, false, 16), (1189, false, 16), (1190, false, 16), (1192, false, 16), (1193, false, 10), (1196, false, 16), (1197, false, 16), (1198, false, 16), (1204, false, 16), (1206, false, 16), (1220, false, 16), (1221, false, 10), (1222, false, 16), (1224, false, 16), (1225, false, 10), (1228, false, 16), (1229, false, 10), (1230, false, 16), (1236, false, 12), (1238, false, 12), (1252, false, 6), (1253, false, 6), (1254, false, 6), (1256, false, 6), (1260, false, 6), (1261, false, 6), (1262, false, 6), (1268, false, 6), (1270, false, 6), (1284, false, 6), (1286, false, 6), (1288, false, 6), (1292, false, 6), (1294, false, 6), (1300, false, 2), (1302, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse22_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf45 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse22)
    (cert := [(0, true, 10), (1, true, 42), (2, true, 50), (3, true, 50), (4, true, 10), (5, true, 8), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (12, true, 8), (13, true, 10), (14, true, 8), (15, true, 8), (16, true, 10), (22, true, 158), (23, true, 8), (25, true, 10), (26, true, 20), (27, true, 8), (28, true, 8), (30, true, 348), (32, true, 10), (33, true, 10), (35, true, 38), (37, true, 10), (38, true, 26), (40, true, 10), (41, true, 68), (43, true, 42), (44, true, 42), (45, true, 56), (46, true, 16), (47, true, 6), (49, true, 8), (50, true, 8), (52, true, 10), (54, true, 38), (56, true, 58), (58, true, 86), (60, true, 28), (62, true, 30), (65, true, 30), (67, true, 48), (68, true, 8), (69, true, 1), (71, true, 30), (72, true, 20), (73, true, 10), (74, true, 70), (75, true, 10), (77, true, 10), (79, true, 40), (81, true, 10), (82, true, 30), (83, true, 40), (84, true, 10), (85, true, 30), (86, true, 30), (87, true, 30), (88, true, 30), (89, true, 40), (92, true, 30), (93, true, 10), (94, true, 114), (95, false, 158), (96, false, 28), (97, true, 10), (98, false, 348), (99, false, 32), (100, false, 10)])
    (bcert := [(1188, false, 40), (1189, false, 40), (1190, false, 40), (1192, false, 40), (1196, false, 40), (1197, false, 40), (1198, false, 40), (1204, false, 40), (1206, false, 40), (1208, false, 40), (1220, false, 40), (1221, false, 30), (1222, false, 40), (1224, false, 10), (1228, false, 40), (1229, false, 30), (1230, false, 40), (1236, false, 10), (1238, false, 10), (1240, false, 10), (1252, false, 30), (1253, false, 30), (1254, false, 30), (1256, false, 30), (1260, false, 30), (1261, false, 30), (1262, false, 30), (1268, false, 30), (1270, false, 30), (1272, false, 30), (1284, false, 30), (1285, false, 20), (1286, false, 30), (1292, false, 30), (1293, false, 20), (1294, false, 30)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse22_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
