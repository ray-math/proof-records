import ProofLab.Erdos1011N41S8L5R127J37T2Sparse11

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse11)
    (cert := [(0, true, 598), (1, true, 806), (2, true, 442), (5, true, 208), (7, true, 130), (8, true, 234), (9, true, 130), (10, true, 52), (11, true, 52), (12, true, 130), (13, true, 1234), (14, true, 598), (15, true, 1052), (16, true, 636), (20, true, 182), (21, true, 2538), (22, true, 182), (23, true, 208), (24, true, 182), (25, true, 208), (26, true, 390), (27, true, 208), (28, true, 182), (29, true, 390), (30, true, 182), (31, true, 390), (32, true, 146), (33, true, 780), (35, true, 146), (37, true, 58), (38, true, 146), (39, true, 266), (40, true, 234), (43, true, 26), (46, true, 442), (47, true, 270), (48, true, 780), (49, true, 208), (50, true, 146), (51, true, 58), (52, true, 2), (53, true, 56), (54, true, 182), (56, true, 30), (57, true, 28), (58, true, 58), (59, true, 266), (61, true, 26), (63, true, 146), (64, true, 26), (65, true, 208), (66, true, 26), (67, true, 208), (68, true, 29), (69, true, 88), (70, true, 598), (71, true, 806), (72, true, 234), (74, true, 182), (75, true, 208), (76, true, 26), (77, true, 208), (78, true, 182), (79, true, 208), (80, true, 26), (81, true, 26), (82, true, 208), (83, true, 26), (84, true, 208), (85, true, 182), (86, true, 182), (87, true, 26), (88, true, 182), (89, true, 1832), (90, false, 2538), (91, true, 390), (92, false, 662), (93, true, 1492), (94, true, 780), (95, true, 1052)])
    (bcert := [(1252, false, 182), (1253, false, 182), (1254, false, 182), (1256, false, 182), (1257, false, 182), (1260, false, 182), (1262, false, 182), (1268, false, 182), (1272, false, 182), (1284, false, 182), (1285, false, 182), (1286, false, 156), (1288, false, 182), (1289, false, 182), (1292, false, 156), (1294, false, 156), (1300, false, 182), (1304, false, 182), (1316, false, 182), (1320, false, 182), (1348, false, 182), (1352, false, 182)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R127J37t2_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 127 37 2 ++ [⟨[(174, (1 : Int))], none, some (0 : Int)⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R127J37t2_sparse11)
    (cert := [(0, true, 4), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (11, true, 2), (14, true, 2), (17, true, 2), (18, true, 4), (19, true, 4), (21, true, 10), (25, true, 2), (26, true, 2), (27, true, 2), (31, true, 2), (32, true, 2), (34, true, 14), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (41, true, 2), (42, true, 2), (44, true, 2), (45, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (55, true, 2), (57, true, 2), (58, true, 2), (60, true, 2), (62, true, 2), (64, true, 2), (65, true, 2), (66, true, 2), (68, true, 1), (70, true, 4), (71, true, 4), (72, true, 2), (73, true, 2), (89, true, 2), (90, false, 10), (91, true, 2), (92, true, 10), (93, false, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R127J37t2_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
