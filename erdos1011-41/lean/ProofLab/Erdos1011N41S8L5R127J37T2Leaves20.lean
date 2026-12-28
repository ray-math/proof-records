import ProofLab.Erdos1011N41S8L5R127J37T2Sparse20

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse20)
    (cert := [(0, true, 23), (1, true, 28), (3, true, 15), (5, true, 15), (6, true, 5), (8, true, 10), (9, true, 3), (10, true, 5), (13, true, 28), (14, true, 33), (15, true, 70), (17, true, 13), (18, true, 15), (19, true, 5), (20, true, 5), (21, true, 5), (22, true, 5), (24, true, 13), (25, true, 13), (26, true, 13), (27, true, 16), (28, true, 21), (29, true, 6), (30, true, 21), (32, true, 11), (33, true, 16), (34, true, 10), (36, true, 7), (37, true, 21), (39, true, 7), (40, true, 5), (43, true, 7), (44, true, 7), (45, true, 7), (46, true, 5), (47, true, 23), (48, true, 28), (49, true, 10), (51, true, 6), (52, true, 7), (53, true, 7), (54, true, 7), (55, true, 7), (56, true, 7), (57, true, 6), (58, true, 6), (59, true, 1), (60, true, 5), (61, true, 61), (62, true, 15), (63, true, 16), (64, true, 6), (66, false, 5), (67, true, 6), (68, true, 16), (69, true, 16), (70, true, 16), (71, true, 16), (72, false, 70)])
    (bcert := [(1252, false, 6), (1253, false, 6), (1254, false, 6), (1256, false, 6), (1257, false, 1), (1260, false, 6), (1261, false, 5), (1262, false, 6), (1268, false, 6), (1284, false, 6), (1285, false, 1), (1286, false, 5), (1288, false, 6), (1289, false, 1), (1292, false, 5), (1294, false, 5), (1316, false, 6), (1317, false, 5), (1318, false, 6), (1320, false, 5), (1324, false, 6), (1325, false, 5), (1326, false, 6), (1348, false, 5), (1350, false, 5), (1352, false, 5), (1356, false, 5), (1358, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse20_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse20)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 6), (3, true, 6), (4, true, 3), (5, true, 4), (7, true, 4), (11, true, 2), (12, true, 2), (13, true, 6), (14, true, 17), (16, true, 10), (18, true, 24), (21, true, 14), (23, true, 4), (27, true, 6), (28, true, 6), (30, true, 6), (31, true, 4), (32, true, 10), (33, true, 10), (34, true, 6), (35, true, 4), (37, true, 10), (38, true, 4), (41, true, 3), (42, true, 4), (46, true, 3), (47, true, 6), (48, true, 6), (49, true, 6), (50, true, 4), (61, true, 23), (62, true, 24), (63, true, 6), (66, false, 14), (67, true, 7), (68, true, 10), (69, true, 3), (70, true, 3), (71, true, 7), (72, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse20_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
