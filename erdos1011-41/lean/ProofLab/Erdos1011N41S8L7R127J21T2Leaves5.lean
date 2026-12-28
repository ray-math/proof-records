import ProofLab.Erdos1011N41S8L7R127J21T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R127J21t2_sparse5)
    (cert := [(0, true, 42), (1, true, 8), (3, true, 34), (4, true, 42), (5, true, 8), (7, true, 6), (8, true, 2), (13, true, 34), (15, true, 12), (17, true, 6), (18, true, 12), (19, true, 2), (20, true, 6), (21, true, 6), (22, true, 22), (23, true, 2), (26, true, 2), (27, true, 8), (29, true, 6), (30, true, 6), (32, true, 2), (34, true, 6), (35, true, 2), (37, true, 2), (38, true, 2), (40, true, 6), (41, true, 6), (43, true, 6), (45, true, 6), (49, true, 2), (50, true, 2), (51, true, 1), (52, true, 32), (55, true, 14), (57, true, 8), (58, true, 14), (59, true, 6), (60, true, 14), (62, true, 34), (64, false, 12), (65, true, 12), (66, true, 22)])
    (bcert := [(1252, false, 14), (1253, false, 14), (1254, false, 14), (1256, false, 14), (1257, false, 14), (1260, false, 14), (1268, false, 14), (1269, false, 14), (1272, false, 14), (1273, false, 14), (1284, false, 14), (1292, false, 14), (1316, false, 14), (1318, false, 14)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R127J21t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R127J21t2_sparse5)
    (cert := [(0, true, 19), (1, true, 19), (2, true, 13), (3, true, 29), (4, true, 23), (5, true, 13), (6, true, 23), (7, true, 3), (9, true, 20), (10, true, 10), (11, true, 3), (12, true, 3), (13, true, 19), (14, true, 13), (16, true, 9), (17, true, 6), (20, true, 6), (21, true, 6), (24, true, 3), (25, true, 3), (27, true, 3), (28, true, 3), (29, true, 6), (31, true, 6), (33, true, 6), (36, true, 1), (37, true, 5), (39, true, 62), (41, true, 6), (42, true, 6), (44, true, 6), (46, true, 6), (47, true, 6), (48, true, 6), (49, true, 6), (51, true, 3), (52, true, 19), (53, true, 3), (54, true, 6), (55, true, 10), (56, true, 6), (60, true, 4), (61, true, 10), (62, true, 19), (63, true, 13), (64, true, 9), (65, false, 20), (66, false, 68)])
    (bcert := [(1252, false, 10), (1253, false, 10), (1254, false, 10), (1256, false, 10), (1260, false, 10), (1261, false, 4), (1262, false, 10), (1268, false, 10), (1272, false, 10), (1284, false, 10), (1285, false, 10), (1286, false, 10), (1288, false, 10), (1292, false, 10), (1293, false, 4), (1294, false, 10), (1316, false, 10), (1318, false, 10), (1324, false, 10), (1326, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R127J21t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
