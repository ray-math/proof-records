import ProofLab.Erdos1011N41S8L5R125J101T3Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t3_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t3_sparse8)
    (cert := [(0, true, 78), (2, true, 570), (3, true, 142), (5, true, 148), (8, true, 6), (9, true, 6), (12, true, 6), (13, true, 6), (14, true, 564), (15, true, 70), (17, true, 6), (19, true, 6), (20, true, 72), (21, true, 564), (22, true, 148), (23, true, 148), (24, true, 154), (26, true, 214), (29, true, 356), (30, true, 142), (31, true, 70), (33, true, 6), (34, true, 6), (35, true, 70), (36, true, 6), (37, true, 6), (38, true, 422), (43, true, 70), (44, true, 70), (45, true, 70), (47, true, 212), (48, true, 142), (49, true, 18), (50, true, 130), (51, true, 118), (52, true, 30), (53, true, 142), (54, true, 1), (55, true, 70), (57, true, 154), (58, true, 154), (59, true, 148), (60, true, 570), (61, true, 154), (62, true, 142), (63, true, 6), (64, true, 6), (65, true, 6), (66, true, 6), (67, true, 6), (68, true, 6), (69, true, 6), (70, true, 6), (71, true, 6), (72, true, 6), (73, true, 6), (74, true, 6), (75, true, 6), (76, true, 6), (79, true, 6), (81, true, 6), (82, true, 72), (83, true, 564), (84, true, 142), (86, true, 564), (87, false, 422)])
    (bcert := [(108, false, 72), (110, false, 214), (116, false, 72), (118, false, 66), (236, false, 66), (238, false, 54), (1252, false, 6), (1253, false, 6), (1256, false, 6), (1260, false, 6), (1268, false, 6), (1272, false, 6), (1284, false, 6), (1285, false, 6), (1316, false, 6), (1317, false, 6), (1348, false, 6), (1349, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J101t3_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(312, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 101 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(312, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J101t3_sparse8)
    (cert := [(0, true, 82), (1, true, 62), (2, true, 66), (3, true, 56), (4, true, 30), (5, true, 30), (6, true, 8), (7, true, 18), (9, true, 10), (10, true, 22), (11, true, 4), (13, true, 10), (16, true, 26), (18, true, 10), (20, true, 82), (22, true, 30), (24, true, 6), (25, true, 54), (26, true, 30), (27, true, 26), (28, true, 34), (30, true, 122), (32, true, 44), (34, true, 10), (37, true, 10), (39, true, 56), (40, true, 56), (41, true, 26), (42, true, 108), (46, true, 30), (52, true, 10), (56, true, 15), (57, true, 92), (58, true, 92), (59, true, 56), (60, true, 56), (61, true, 118), (62, true, 30), (63, true, 26), (65, true, 10), (67, true, 10), (69, true, 10), (71, true, 10), (73, true, 10), (75, true, 10), (77, true, 26), (78, true, 26), (80, true, 26), (81, true, 10), (82, true, 82), (84, true, 122), (87, true, 246), (88, false, 44)])
    (bcert := [(1126, false, 26), (1134, false, 26), (1142, false, 26), (1158, false, 26), (1190, false, 26), (1222, false, 26), (1252, false, 26), (1253, false, 26), (1254, false, 26), (1256, false, 26), (1257, false, 16), (1260, false, 26), (1268, false, 26), (1272, false, 26), (1284, false, 26), (1285, false, 26), (1286, false, 26), (1288, false, 16), (1289, false, 16), (1292, false, 26), (1300, false, 16), (1304, false, 16), (1316, false, 26), (1317, false, 26), (1318, false, 26), (1320, false, 16), (1321, false, 16), (1324, false, 26), (1332, false, 16), (1336, false, 16), (1348, false, 26), (1349, false, 26), (1350, false, 26), (1352, false, 16), (1353, false, 16), (1356, false, 26), (1364, false, 16), (1368, false, 16)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J101t3_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
