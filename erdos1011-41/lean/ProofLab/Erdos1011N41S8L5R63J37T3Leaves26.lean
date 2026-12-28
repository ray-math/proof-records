import ProofLab.Erdos1011N41S8L5R63J37T3Sparse26

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf52 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1193, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1193, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse26)
    (cert := [(0, true, 24), (1, true, 20), (2, true, 24), (3, true, 16), (4, true, 6), (5, true, 22), (6, true, 18), (7, true, 2), (10, true, 10), (11, true, 10), (12, true, 2), (13, true, 10), (16, true, 22), (17, true, 22), (18, true, 24), (20, true, 2), (21, true, 76), (22, true, 10), (23, true, 10), (25, true, 10), (26, true, 2), (27, true, 10), (28, true, 4), (29, true, 24), (31, true, 12), (32, true, 2), (33, true, 28), (34, true, 12), (35, true, 16), (36, true, 4), (37, true, 12), (38, true, 8), (41, true, 2), (42, true, 20), (44, true, 14), (45, true, 18), (46, true, 20), (50, true, 12), (51, true, 12), (53, true, 34), (54, true, 2), (59, true, 10), (60, true, 1), (61, true, 22), (62, true, 6), (63, true, 22), (64, true, 2), (87, true, 28), (89, false, 76), (90, false, 4), (92, true, 24), (93, true, 10), (94, true, 56), (97, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse26_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf53 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1193, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1193, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse26)
    (cert := [(0, true, 6), (2, true, 48), (5, true, 44), (6, true, 44), (7, true, 42), (8, true, 2), (9, true, 2), (10, true, 1), (11, true, 1), (12, true, 2), (13, true, 1), (14, true, 22), (15, true, 128), (16, true, 6), (19, true, 108), (20, true, 24), (21, true, 329), (22, true, 1), (23, true, 2), (24, true, 38), (25, true, 1), (27, true, 1), (29, true, 2), (30, true, 38), (31, true, 40), (32, true, 38), (33, true, 24), (34, true, 23), (35, true, 47), (37, true, 40), (39, true, 131), (40, true, 45), (41, true, 16), (43, true, 2), (44, true, 3), (47, true, 2), (48, true, 3), (49, true, 1), (50, true, 40), (52, true, 2), (53, true, 42), (54, true, 39), (55, true, 4), (56, true, 4), (57, true, 5), (58, true, 1), (61, true, 6), (62, true, 48), (63, true, 2), (65, true, 2), (66, true, 18), (67, true, 22), (68, true, 36), (69, true, 36), (70, true, 36), (71, true, 36), (72, true, 14), (73, true, 36), (74, true, 14), (75, true, 4), (76, true, 36), (77, true, 36), (78, true, 36), (79, true, 4), (80, true, 4), (81, true, 4), (82, true, 14), (83, true, 4), (84, true, 4), (85, true, 18), (86, true, 18), (87, true, 24), (88, false, 16), (89, false, 329), (91, true, 150), (92, true, 2), (93, true, 2), (94, true, 4), (95, true, 67), (97, true, 173), (98, false, 108)])
    (bcert := [(1188, false, 18), (1189, false, 18), (1190, false, 18), (1192, false, 18), (1196, false, 18), (1198, false, 18), (1204, false, 18), (1206, false, 14), (1208, false, 14), (1220, false, 18), (1222, false, 14), (1224, false, 18), (1228, false, 14), (1230, false, 14), (1236, false, 14), (1238, false, 10), (1240, false, 14), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1261, false, 4), (1262, false, 4), (1268, false, 4), (1270, false, 4), (1284, false, 4), (1286, false, 4), (1288, false, 4), (1292, false, 4), (1294, false, 4), (1316, false, 4), (1318, false, 4), (1324, false, 4), (1326, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse26_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
