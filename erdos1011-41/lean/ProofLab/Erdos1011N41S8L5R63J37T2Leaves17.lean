import ProofLab.Erdos1011N41S8L5R63J37T2Sparse17

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf34 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse17)
    (cert := [(0, true, 72), (1, true, 100), (2, true, 120), (4, true, 72), (5, true, 72), (6, true, 16), (7, true, 23), (8, true, 24), (9, true, 24), (10, true, 24), (11, true, 24), (12, true, 20), (13, true, 22), (14, true, 1), (15, true, 20), (16, true, 20), (17, true, 23), (18, true, 23), (19, true, 2), (20, true, 1), (22, true, 3), (23, true, 216), (24, true, 20), (25, true, 164), (26, true, 23), (27, true, 20), (28, true, 147), (31, true, 704), (32, true, 23), (33, true, 23), (34, true, 63), (35, true, 3), (37, true, 3), (38, true, 23), (39, true, 60), (40, true, 23), (41, true, 111), (42, true, 100), (43, true, 100), (44, true, 120), (45, true, 3), (46, true, 40), (47, true, 60), (48, true, 1), (49, true, 39), (50, true, 51), (51, true, 23), (52, true, 111), (53, true, 3), (54, true, 63), (55, true, 151), (56, true, 3), (57, true, 91), (59, true, 51), (60, true, 48), (61, true, 91), (63, true, 3), (64, true, 17), (65, true, 72), (66, true, 97), (67, true, 24), (68, true, 96), (71, true, 48), (73, true, 48), (74, true, 48), (76, true, 48), (78, true, 48), (80, true, 48), (81, true, 48), (82, true, 48), (83, true, 48), (84, true, 48), (85, true, 48), (87, true, 48), (88, true, 260), (89, false, 216), (90, false, 63), (91, false, 164), (92, false, 704), (93, false, 167)])
    (bcert := [(1188, false, 48), (1189, false, 48), (1190, false, 48), (1192, false, 48), (1196, false, 48), (1197, false, 48), (1198, false, 48), (1204, false, 48), (1206, false, 48), (1220, false, 48), (1222, false, 48), (1224, false, 48), (1228, false, 48), (1230, false, 48), (1252, false, 48), (1253, false, 48), (1254, false, 48), (1256, false, 48), (1260, false, 48), (1261, false, 48), (1262, false, 48), (1268, false, 48), (1270, false, 48), (1284, false, 48), (1286, false, 48), (1288, false, 48), (1292, false, 48), (1294, false, 48)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse17_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf35 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse17)
    (cert := [(0, true, 2), (1, true, 5), (2, true, 2), (3, true, 1), (10, true, 2), (21, true, 1), (23, true, 6), (25, true, 1), (29, true, 5), (30, true, 4), (31, true, 9), (36, true, 1), (42, true, 1), (43, true, 1), (44, true, 2), (45, true, 1), (50, true, 1), (53, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 1), (60, true, 2), (62, true, 1), (65, true, 2), (66, true, 2), (68, true, 2), (69, true, 1), (70, true, 1), (72, true, 1), (73, true, 1), (75, true, 1), (77, true, 1), (78, true, 1), (79, true, 1), (80, true, 1), (81, true, 2), (82, true, 1), (83, true, 1), (84, true, 1), (85, true, 1), (86, true, 1), (88, true, 4), (89, false, 6), (91, false, 1), (92, false, 9), (93, true, 5), (95, false, 4)])
    (bcert := [(1188, false, 1), (1189, false, 1), (1190, false, 1), (1192, false, 1), (1193, false, 1), (1196, false, 1), (1198, false, 1), (1204, false, 1), (1206, false, 1), (1220, false, 1), (1221, false, 1), (1224, false, 1), (1225, false, 1), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1257, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1270, false, 1), (1284, false, 1), (1285, false, 1), (1288, false, 1), (1289, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse17_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
