import ProofLab.Erdos1011N41S8L5R63J37T3Sparse20

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse20)
    (cert := [(0, true, 6), (1, true, 29), (2, true, 24), (3, true, 24), (8, true, 18), (9, true, 4), (10, true, 2), (11, true, 2), (12, true, 1), (13, true, 1), (14, true, 6), (15, true, 4), (16, true, 1), (19, true, 24), (20, true, 58), (21, true, 2), (22, true, 34), (25, true, 14), (26, true, 24), (27, true, 19), (30, true, 138), (31, true, 1), (32, true, 18), (33, true, 1), (35, true, 1), (36, true, 2), (38, true, 57), (39, true, 18), (40, true, 18), (41, true, 2), (43, true, 18), (47, true, 6), (48, true, 3), (49, true, 20), (51, true, 39), (52, true, 23), (53, true, 14), (54, true, 2), (56, true, 3), (57, true, 2), (60, true, 20), (61, true, 2), (62, true, 22), (64, true, 19), (69, true, 1), (70, true, 1), (71, true, 6), (72, true, 28), (73, true, 2), (76, true, 10), (77, true, 4), (78, true, 4), (79, true, 8), (81, true, 8), (82, true, 8), (83, true, 8), (87, true, 4), (88, true, 8), (89, true, 4), (91, true, 8), (92, true, 8), (93, true, 8), (98, true, 4), (100, true, 4), (101, true, 4), (102, true, 4), (103, true, 6), (104, false, 14), (105, false, 138), (106, false, 2), (107, true, 82), (108, false, 57), (109, false, 34), (110, true, 43), (111, true, 59)])
    (bcert := [(1188, false, 4), (1189, false, 4), (1190, false, 4), (1192, false, 4), (1196, false, 4), (1204, false, 4), (1208, false, 4), (1220, false, 4), (1222, false, 4), (1224, false, 4), (1228, false, 4), (1236, false, 4), (1240, false, 4), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1261, false, 4), (1262, false, 4), (1268, false, 4), (1270, false, 4), (1284, false, 4), (1286, false, 4), (1288, false, 4), (1316, false, 4), (1318, false, 4), (1320, false, 4), (1348, false, 4), (1350, false, 4), (1352, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse20_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse20)
    (cert := [(0, true, 19), (1, true, 17), (2, true, 27), (3, true, 16), (4, true, 7), (5, true, 16), (6, true, 2), (7, true, 8), (10, true, 6), (11, true, 5), (12, true, 5), (13, true, 5), (16, true, 5), (17, true, 2), (18, true, 1), (19, true, 10), (20, true, 10), (21, true, 10), (23, true, 8), (24, true, 20), (27, true, 1), (28, true, 3), (29, true, 1), (30, true, 27), (31, true, 5), (32, true, 8), (33, true, 5), (34, true, 115), (37, true, 11), (38, true, 133), (39, true, 8), (42, true, 18), (43, true, 8), (44, true, 11), (45, true, 11), (46, true, 11), (47, true, 25), (48, true, 15), (49, true, 10), (50, true, 8), (52, true, 15), (54, true, 5), (55, true, 5), (56, true, 17), (58, true, 12), (59, true, 11), (60, true, 18), (61, true, 10), (63, true, 28), (65, true, 13), (66, true, 11), (67, true, 11), (68, true, 16), (70, true, 5), (71, true, 19), (72, true, 27), (73, true, 8), (74, true, 2), (75, true, 1), (77, true, 8), (79, true, 8), (80, true, 8), (81, true, 8), (82, true, 8), (83, true, 8), (84, true, 8), (85, true, 8), (86, true, 8), (88, true, 8), (90, true, 8), (91, true, 8), (92, true, 8), (93, true, 8), (94, true, 8), (95, true, 8), (96, true, 8), (97, true, 8), (99, true, 8), (101, true, 8), (103, true, 25), (105, false, 27), (107, true, 20), (108, false, 133), (109, true, 28), (110, false, 120)])
    (bcert := [(1188, false, 8), (1189, false, 8), (1190, false, 8), (1192, false, 8), (1196, false, 8), (1197, false, 8), (1198, false, 8), (1204, false, 8), (1206, false, 8), (1220, false, 8), (1222, false, 8), (1224, false, 8), (1228, false, 8), (1230, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse20_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
