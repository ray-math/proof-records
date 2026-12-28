import ProofLab.Erdos1011N41S8L5R63J37T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse1)
    (cert := [(0, true, 14), (1, true, 2), (2, true, 25), (3, true, 6), (4, true, 4), (5, true, 14), (7, true, 3), (8, true, 6), (10, true, 3), (11, true, 33), (12, true, 3), (15, true, 8), (16, true, 4), (18, true, 4), (19, true, 2), (20, true, 4), (21, true, 2), (24, true, 79), (25, true, 4), (26, true, 6), (28, true, 62), (30, true, 2), (31, true, 4), (32, true, 23), (38, true, 6), (44, true, 10), (46, true, 6), (47, true, 8), (48, true, 8), (49, true, 10), (51, true, 8), (54, true, 6), (55, true, 3), (56, true, 5), (57, true, 3), (59, true, 3), (60, true, 12), (61, true, 8), (62, true, 12), (63, true, 8), (64, true, 8), (65, true, 3), (66, true, 1), (67, true, 1), (69, true, 2), (70, true, 14), (71, true, 14), (72, true, 6), (73, true, 16), (78, true, 8), (79, true, 8), (80, true, 8), (81, true, 8), (82, true, 8), (83, true, 8), (84, true, 8), (85, true, 8), (86, true, 8), (88, false, 10), (89, false, 79), (90, false, 6), (91, true, 6), (92, false, 66), (93, false, 25)])
    (bcert := [(1188, false, 8), (1189, false, 8), (1190, false, 8), (1192, false, 8), (1193, false, 8), (1196, false, 8), (1198, false, 8), (1204, false, 8), (1206, false, 8), (1208, false, 8), (1220, false, 8), (1221, false, 8), (1224, false, 8), (1225, false, 8), (1236, false, 8), (1240, false, 8), (1252, false, 8), (1253, false, 8), (1254, false, 8), (1256, false, 8), (1257, false, 8), (1260, false, 8), (1262, false, 8), (1268, false, 8), (1270, false, 8), (1272, false, 8), (1284, false, 8), (1285, false, 8), (1288, false, 8), (1289, false, 8), (1300, false, 8), (1304, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse1)
    (cert := [(0, true, 16), (1, true, 7), (3, true, 8), (5, true, 8), (6, true, 1), (8, true, 8), (9, true, 4), (10, true, 8), (13, true, 1), (14, true, 8), (16, true, 4), (17, true, 1), (18, true, 4), (20, true, 4), (22, true, 1), (23, true, 1), (24, true, 84), (25, true, 4), (26, true, 8), (27, true, 1), (28, true, 40), (29, true, 8), (31, true, 4), (33, true, 16), (34, true, 12), (35, true, 12), (36, true, 1), (37, true, 1), (38, true, 9), (39, true, 8), (40, true, 8), (41, true, 8), (42, true, 1), (43, true, 4), (44, true, 8), (45, true, 1), (46, true, 9), (47, true, 8), (48, true, 8), (49, true, 4), (50, true, 8), (52, true, 8), (53, true, 1), (54, true, 9), (57, true, 1), (58, true, 1), (59, true, 7), (60, true, 17), (61, true, 8), (62, true, 13), (63, true, 8), (66, true, 5), (68, true, 1), (69, true, 3), (70, true, 16), (71, true, 15), (72, true, 8), (73, true, 8), (74, true, 8), (75, true, 8), (76, true, 8), (77, true, 8), (78, true, 8), (80, true, 8), (81, true, 8), (82, true, 8), (85, true, 8), (87, true, 8), (88, false, 12), (89, false, 84), (90, false, 9), (91, true, 8), (92, false, 44), (93, true, 40)])
    (bcert := [(1188, false, 8), (1189, false, 8), (1190, false, 8), (1192, false, 8), (1193, false, 8), (1196, false, 8), (1198, false, 8), (1204, false, 8), (1206, false, 8), (1208, false, 8), (1220, false, 8), (1221, false, 8), (1222, false, 8), (1224, false, 8), (1225, false, 8), (1236, false, 8), (1238, false, 8), (1240, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
