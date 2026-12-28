import ProofLab.Erdos1011N41S8L5R63J37T2Sparse30

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf60 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(205, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(205, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse30)
    (cert := [(0, true, 15), (2, true, 12), (3, true, 15), (5, true, 11), (7, true, 12), (12, true, 1), (13, true, 1), (14, true, 1), (20, true, 12), (21, true, 12), (22, true, 12), (23, true, 12), (24, true, 12), (25, true, 12), (26, true, 66), (33, true, 12), (35, true, 12), (38, true, 12), (41, true, 12), (42, true, 15), (43, true, 3), (45, true, 15), (46, true, 15), (49, true, 12), (52, true, 3), (54, true, 12), (56, true, 24), (58, true, 3), (60, true, 3), (62, true, 3), (65, true, 3), (70, true, 6), (71, true, 15), (72, true, 15), (73, true, 12), (74, true, 6), (75, true, 3), (77, true, 3), (78, true, 3), (79, true, 3), (80, true, 3), (82, true, 3), (84, true, 3), (85, true, 3), (86, true, 3), (88, true, 15), (89, false, 66), (91, true, 18), (93, true, 60)])
    (bcert := [(1188, false, 3), (1189, false, 3), (1190, false, 3), (1192, false, 3), (1193, false, 3), (1196, false, 3), (1198, false, 3), (1204, false, 3), (1206, false, 3), (1208, false, 3), (1220, false, 3), (1221, false, 3), (1224, false, 3), (1225, false, 3), (1236, false, 3), (1240, false, 3), (1252, false, 3), (1253, false, 3), (1254, false, 3), (1256, false, 3), (1257, false, 3), (1260, false, 3), (1262, false, 3), (1268, false, 3), (1270, false, 3), (1272, false, 3), (1284, false, 3), (1285, false, 3), (1288, false, 3), (1289, false, 3), (1300, false, 3), (1304, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse30_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf61 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse30)
    (cert := [(0, true, 78), (1, true, 28), (3, true, 2), (4, true, 30), (6, true, 78), (7, true, 30), (8, true, 12), (9, true, 18), (10, true, 30), (11, true, 18), (15, true, 20), (16, true, 20), (17, true, 10), (18, true, 20), (19, true, 10), (20, true, 12), (27, true, 30), (28, true, 274), (29, true, 20), (30, true, 10), (31, true, 360), (32, true, 10), (34, true, 12), (36, true, 50), (37, true, 6), (39, true, 6), (40, true, 58), (41, true, 58), (42, true, 78), (44, true, 40), (46, true, 50), (47, true, 40), (48, true, 48), (50, true, 12), (51, true, 48), (53, true, 12), (55, true, 24), (57, true, 18), (59, true, 2), (61, true, 48), (63, true, 48), (64, true, 48), (66, true, 50), (67, true, 5), (68, true, 2), (69, true, 8), (71, true, 78), (72, true, 78), (73, true, 30), (74, true, 96), (76, true, 48), (77, true, 48), (80, true, 48), (81, true, 48), (82, true, 48), (83, true, 48), (84, true, 48), (85, true, 48), (87, true, 48), (88, true, 144), (89, true, 30), (90, false, 294), (91, false, 380)])
    (bcert := [(1188, false, 48), (1189, false, 48), (1190, false, 48), (1192, false, 48), (1193, false, 48), (1196, false, 48), (1197, false, 48), (1198, false, 48), (1204, false, 48), (1206, false, 48), (1220, false, 48), (1221, false, 48), (1224, false, 48), (1225, false, 48), (1228, false, 48), (1229, false, 48), (1252, false, 48), (1253, false, 48), (1254, false, 48), (1256, false, 48), (1257, false, 48), (1260, false, 48), (1261, false, 48), (1262, false, 48), (1268, false, 48), (1270, false, 48), (1284, false, 48), (1285, false, 48), (1288, false, 48), (1289, false, 48), (1292, false, 48), (1293, false, 48)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse30_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
