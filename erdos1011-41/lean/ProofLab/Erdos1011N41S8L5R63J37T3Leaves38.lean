import ProofLab.Erdos1011N41S8L5R63J37T3Sparse38

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf76 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse38)
    (cert := [(0, true, 14), (1, true, 6), (2, true, 18), (3, true, 6), (4, true, 10), (5, true, 2), (6, true, 6), (7, true, 4), (12, true, 12), (13, true, 8), (14, true, 6), (15, true, 4), (16, true, 40), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 60), (21, true, 54), (22, true, 6), (24, true, 50), (26, true, 8), (27, true, 44), (28, true, 30), (29, true, 6), (30, true, 6), (31, true, 6), (33, true, 6), (34, true, 6), (35, true, 4), (36, true, 2), (37, true, 12), (39, true, 4), (40, true, 8), (41, true, 4), (42, true, 3), (43, true, 18), (44, true, 14), (45, true, 6), (46, true, 8), (47, true, 8), (48, true, 4), (50, true, 8), (57, true, 4), (58, true, 8), (59, true, 4), (60, true, 4), (61, true, 4), (63, true, 4), (65, true, 4), (68, true, 44), (69, false, 30), (70, true, 40), (71, true, 10), (72, false, 16), (73, true, 54), (74, true, 60), (75, true, 10), (76, true, 10), (77, false, 50)])
    (bcert := [(1188, false, 8), (1189, false, 8), (1192, false, 8), (1193, false, 4), (1196, false, 8), (1197, false, 4), (1198, false, 8), (1204, false, 8), (1206, false, 8), (1208, false, 4), (1220, false, 8), (1221, false, 8), (1222, false, 4), (1224, false, 4), (1225, false, 4), (1228, false, 4), (1229, false, 4), (1230, false, 4), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1262, false, 4), (1268, false, 4), (1272, false, 4), (1284, false, 4), (1285, false, 4), (1316, false, 4), (1317, false, 4), (1318, false, 4), (1320, false, 4), (1324, false, 4), (1326, false, 4), (1348, false, 4), (1349, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse38_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf77 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse38)
    (cert := [(0, true, 12), (1, true, 8), (2, true, 20), (4, true, 20), (5, true, 6), (8, true, 4), (9, true, 4), (10, true, 6), (11, true, 6), (13, true, 20), (14, true, 6), (16, true, 72), (17, true, 18), (18, true, 14), (19, true, 18), (20, true, 14), (21, true, 8), (22, true, 6), (23, true, 2), (25, true, 20), (27, true, 84), (28, true, 66), (29, true, 6), (30, true, 14), (31, true, 6), (32, true, 2), (33, true, 6), (34, true, 14), (36, true, 6), (37, true, 20), (38, true, 8), (42, true, 3), (43, true, 12), (44, true, 26), (45, true, 6), (46, true, 14), (47, true, 20), (49, true, 2), (51, true, 2), (52, true, 8), (53, true, 2), (54, true, 8), (55, true, 8), (56, true, 8), (60, true, 8), (62, true, 6), (64, true, 6), (66, true, 6), (67, true, 2), (68, true, 84), (69, false, 68), (70, true, 72), (71, true, 14), (72, false, 34), (73, true, 8), (74, true, 14), (75, true, 18), (76, true, 18), (77, true, 20)])
    (bcert := [(1188, false, 14), (1189, false, 14), (1192, false, 14), (1196, false, 14), (1197, false, 14), (1198, false, 14), (1204, false, 14), (1206, false, 14), (1208, false, 8), (1220, false, 14), (1222, false, 14), (1224, false, 14), (1228, false, 8), (1230, false, 8), (1236, false, 8), (1238, false, 8), (1240, false, 8), (1252, false, 6), (1253, false, 6), (1254, false, 6), (1256, false, 6), (1260, false, 6), (1261, false, 4), (1268, false, 6), (1270, false, 6), (1284, false, 6), (1286, false, 6), (1288, false, 6), (1292, false, 6), (1316, false, 6), (1318, false, 6), (1320, false, 6), (1332, false, 6), (1334, false, 6), (1348, false, 6), (1350, false, 6), (1352, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse38_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
