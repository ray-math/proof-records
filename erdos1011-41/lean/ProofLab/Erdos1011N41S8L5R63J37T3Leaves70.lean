import ProofLab.Erdos1011N41S8L5R63J37T3Sparse70

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf140 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(206, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse70)
    (cert := [(0, true, 6), (1, true, 6), (2, true, 4), (4, true, 11), (6, true, 5), (8, true, 3), (9, true, 3), (11, true, 3), (12, true, 2), (13, true, 3), (15, true, 11), (19, true, 6), (20, true, 6), (22, true, 4), (23, true, 1), (25, true, 3), (27, true, 3), (28, true, 29), (30, true, 5), (33, true, 11), (36, true, 5), (39, true, 11), (40, true, 5), (42, true, 3), (43, true, 6), (44, true, 6), (45, true, 6), (47, true, 3), (48, true, 1), (49, true, 5), (51, true, 1), (52, true, 3), (54, true, 2), (56, true, 9), (58, true, 11), (60, true, 6), (66, true, 5), (68, true, 3), (69, true, 11), (70, true, 6), (71, true, 6), (72, true, 5), (99, true, 16), (101, true, 11), (102, true, 12), (104, false, 32), (105, true, 11), (106, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse70_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf141 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse70)
    (cert := [(0, true, 110), (2, true, 86), (3, true, 36), (4, true, 86), (5, true, 22), (6, true, 12), (7, true, 14), (8, true, 37), (9, true, 37), (10, true, 34), (11, true, 37), (14, true, 2), (16, true, 22), (17, true, 6), (18, true, 28), (21, true, 24), (23, true, 2), (24, true, 2), (25, true, 46), (26, true, 86), (27, true, 37), (29, true, 58), (31, true, 88), (32, true, 252), (33, true, 108), (34, true, 12), (35, true, 2), (37, true, 2), (38, true, 291), (39, true, 76), (40, true, 98), (41, true, 71), (42, true, 40), (44, true, 88), (46, true, 203), (50, true, 34), (53, true, 86), (55, true, 83), (56, true, 28), (57, true, 74), (59, true, 2), (61, true, 74), (62, true, 22), (63, true, 34), (64, true, 24), (65, true, 2), (67, true, 2), (68, true, 37), (69, true, 108), (70, true, 96), (71, true, 74), (73, true, 12), (74, true, 34), (75, true, 2), (76, true, 22), (77, true, 34), (78, true, 24), (79, true, 2), (80, true, 2), (81, true, 12), (82, true, 2), (83, true, 2), (84, true, 10), (85, true, 34), (86, true, 12), (87, true, 2), (88, true, 22), (89, true, 34), (90, true, 24), (91, true, 2), (92, true, 2), (93, true, 10), (94, true, 12), (95, true, 2), (96, true, 12), (97, true, 12), (98, true, 291), (99, true, 174), (100, true, 86), (101, true, 448), (102, true, 88), (103, true, 9), (104, true, 21), (105, false, 324)])
    (bcert := [(1188, false, 12), (1189, false, 12), (1190, false, 12), (1192, false, 12), (1193, false, 12), (1196, false, 12), (1198, false, 10), (1204, false, 12), (1206, false, 12), (1208, false, 12), (1220, false, 12), (1236, false, 10), (1252, false, 12), (1253, false, 12), (1254, false, 12), (1256, false, 12), (1257, false, 12), (1260, false, 12), (1268, false, 12), (1284, false, 12), (1285, false, 12), (1286, false, 10), (1288, false, 12), (1289, false, 12), (1300, false, 10), (1316, false, 12), (1332, false, 12), (1348, false, 12), (1364, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse70_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
