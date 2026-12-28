import ProofLab.Erdos1011N41S8L5R125J37T2Sparse20

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse20)
    (cert := [(0, true, 36), (1, true, 26), (2, true, 26), (3, true, 37), (4, true, 38), (5, true, 73), (6, true, 36), (7, true, 49), (8, true, 12), (9, true, 12), (10, true, 34), (12, true, 12), (14, true, 37), (16, true, 73), (17, true, 36), (18, true, 10), (22, true, 216), (23, true, 34), (24, true, 12), (25, true, 11), (26, true, 37), (27, true, 12), (28, true, 24), (29, true, 24), (30, true, 26), (31, true, 8), (32, true, 26), (33, true, 8), (34, true, 34), (35, true, 70), (36, true, 10), (37, true, 10), (38, true, 10), (41, true, 10), (42, true, 12), (43, true, 11), (44, true, 37), (45, true, 10), (46, true, 13), (52, true, 24), (53, true, 10), (54, true, 10), (55, true, 10), (56, true, 46), (58, true, 10), (59, true, 2), (60, true, 6), (61, true, 2), (62, true, 36), (63, true, 10), (72, true, 109), (73, false, 37), (74, false, 216), (75, false, 37)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse20_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse20)
    (cert := [(0, true, 20), (2, true, 2), (3, true, 22), (5, true, 44), (6, true, 6), (10, true, 6), (11, true, 2), (13, true, 2), (14, true, 36), (15, true, 2), (16, true, 42), (17, true, 6), (18, true, 2), (19, true, 2), (20, true, 14), (21, true, 14), (22, true, 24), (23, true, 6), (26, true, 6), (28, true, 6), (30, true, 6), (33, true, 6), (34, true, 6), (35, true, 12), (38, true, 6), (39, true, 2), (40, true, 6), (44, true, 6), (47, true, 22), (48, true, 22), (49, true, 22), (50, true, 16), (51, true, 16), (56, true, 6), (57, true, 14), (60, true, 3), (61, true, 14), (62, true, 22), (63, true, 4), (64, true, 28), (65, true, 14), (66, true, 14), (67, true, 14), (68, true, 14), (69, true, 14), (70, true, 2), (72, true, 48), (73, false, 50), (74, false, 24), (75, true, 98)])
    (bcert := [(1126, false, 14), (1134, false, 14), (1142, false, 14), (1158, false, 14), (1166, false, 14), (1190, false, 14), (1198, false, 14), (1206, false, 14), (1222, false, 14), (1230, false, 14), (1252, false, 14), (1253, false, 14), (1256, false, 14), (1257, false, 12), (1260, false, 14), (1261, false, 14), (1268, false, 14), (1284, false, 14), (1285, false, 12), (1288, false, 14), (1289, false, 12), (1292, false, 14), (1293, false, 12), (1316, false, 14), (1317, false, 14), (1320, false, 14), (1321, false, 12), (1324, false, 14), (1325, false, 14), (1332, false, 14), (1348, false, 14), (1349, false, 12), (1352, false, 14), (1353, false, 12), (1356, false, 14), (1357, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse20_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
