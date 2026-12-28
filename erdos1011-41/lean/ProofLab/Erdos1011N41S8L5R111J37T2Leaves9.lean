import ProofLab.Erdos1011N41S8L5R111J37T2Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t2_sparse9)
    (cert := [(0, true, 132), (3, true, 132), (4, true, 84), (6, true, 42), (8, true, 42), (9, true, 20), (12, true, 24), (13, true, 24), (14, true, 42), (15, true, 84), (16, true, 104), (17, true, 28), (18, true, 84), (19, true, 28), (21, true, 36), (22, true, 12), (24, true, 28), (25, true, 104), (26, true, 90), (28, true, 84), (29, true, 42), (30, true, 42), (31, true, 20), (34, true, 42), (35, true, 42), (36, true, 42), (38, true, 38), (39, true, 33), (40, true, 20), (41, true, 28), (43, true, 71), (44, true, 42), (45, true, 20), (47, true, 90), (48, true, 36), (49, true, 84), (52, true, 29), (53, true, 20), (55, true, 28), (57, true, 4), (59, true, 25), (60, true, 29), (61, true, 13), (62, true, 112), (63, true, 112), (64, true, 84), (65, true, 20), (66, true, 56), (69, true, 28), (72, true, 28), (74, true, 28), (75, true, 28), (76, true, 28), (79, true, 188), (81, true, 84), (82, true, 194), (83, true, 84)])
    (bcert := [(1140, false, 28), (1142, false, 28), (1144, false, 28), (1172, false, 28), (1176, false, 28), (1204, false, 28), (1206, false, 28), (1208, false, 28), (1236, false, 28), (1240, false, 28), (1252, false, 28), (1253, false, 28), (1254, false, 28), (1256, false, 28), (1257, false, 28), (1260, false, 28), (1262, false, 28), (1284, false, 28), (1285, false, 28), (1288, false, 28), (1289, false, 28), (1316, false, 28), (1317, false, 28), (1318, false, 28), (1320, false, 28), (1321, false, 28), (1324, false, 28), (1326, false, 28), (1348, false, 28), (1349, false, 28), (1352, false, 28), (1353, false, 28)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R111J37t2_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 111 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(197, (1 : Int))], none, some (0 : Int)⟩, ⟨[(238, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R111J37t2_sparse9)
    (cert := [(0, true, 13), (1, true, 1), (2, true, 20), (3, true, 32), (4, true, 28), (5, true, 25), (7, true, 28), (8, true, 14), (10, true, 1), (11, true, 3), (12, true, 4), (14, true, 14), (15, true, 28), (16, true, 28), (17, true, 5), (19, true, 4), (20, true, 4), (23, true, 5), (27, true, 4), (29, true, 14), (30, true, 14), (32, true, 15), (33, true, 14), (34, true, 15), (36, true, 27), (37, true, 28), (41, true, 4), (42, true, 28), (44, true, 14), (46, true, 18), (47, true, 6), (48, true, 18), (49, true, 28), (50, true, 1), (51, true, 14), (54, true, 1), (55, true, 5), (56, true, 2), (58, true, 13), (60, true, 14), (62, true, 32), (63, true, 33), (64, true, 28), (66, true, 6), (67, true, 3), (68, true, 4), (69, true, 4), (70, true, 1), (71, true, 1), (72, true, 5), (73, true, 1), (74, true, 5), (75, true, 1), (76, true, 4), (77, true, 1), (79, true, 56), (80, true, 29)])
    (bcert := [(1140, false, 1), (1142, false, 1), (1144, false, 1), (1172, false, 1), (1176, false, 1), (1204, false, 1), (1206, false, 1), (1252, false, 5), (1253, false, 5), (1254, false, 5), (1256, false, 5), (1257, false, 5), (1260, false, 5), (1262, false, 5), (1284, false, 5), (1285, false, 5), (1286, false, 1), (1288, false, 5), (1289, false, 5), (1316, false, 5), (1317, false, 4), (1318, false, 5), (1320, false, 4), (1321, false, 4), (1324, false, 5), (1326, false, 5), (1348, false, 4), (1349, false, 4), (1352, false, 4), (1353, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R111J37t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
