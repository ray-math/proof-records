import ProofLab.Erdos1011N41S8L7R127J21T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R127J21t2_sparse4)
    (cert := [(0, true, 48), (1, true, 2), (3, true, 18), (4, true, 4), (5, true, 14), (6, true, 4), (7, true, 24), (8, true, 22), (9, true, 48), (11, true, 18), (12, true, 6), (14, true, 10), (15, true, 34), (16, true, 4), (17, true, 16), (18, true, 10), (19, true, 124), (22, true, 10), (23, true, 10), (24, true, 2), (25, true, 10), (27, true, 2), (28, true, 4), (29, true, 4), (31, true, 10), (33, true, 20), (35, true, 10), (36, true, 2), (38, true, 10), (39, true, 2), (42, true, 12), (43, true, 10), (44, true, 2), (45, true, 8), (46, true, 2), (47, true, 10), (48, true, 10), (49, true, 14), (50, true, 10), (51, true, 10), (53, true, 24), (55, true, 5), (57, true, 32), (58, true, 4), (59, true, 2), (60, true, 14), (62, true, 14), (64, true, 14), (66, true, 14), (67, true, 14), (68, true, 14), (69, true, 34), (70, true, 4), (71, false, 16), (72, false, 124)])
    (bcert := [(1252, false, 14), (1253, false, 14), (1254, false, 14), (1256, false, 14), (1257, false, 14), (1260, false, 14), (1262, false, 14), (1268, false, 14), (1284, false, 14), (1286, false, 14), (1292, false, 14), (1294, false, 14), (1316, false, 14), (1318, false, 14), (1324, false, 14), (1326, false, 14)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R127J21t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R127J21t2_sparse4)
    (cert := [(0, true, 14), (2, true, 2), (3, true, 6), (6, true, 2), (7, true, 10), (9, true, 14), (10, true, 2), (11, true, 6), (12, true, 4), (13, true, 6), (15, true, 10), (16, true, 2), (17, true, 2), (18, true, 4), (20, true, 6), (21, true, 6), (23, true, 4), (25, true, 2), (26, true, 36), (29, true, 6), (30, true, 4), (32, true, 6), (34, true, 12), (35, true, 4), (37, true, 2), (40, true, 2), (41, true, 2), (43, true, 2), (45, true, 2), (47, true, 4), (48, true, 2), (50, true, 2), (51, true, 2), (52, true, 4), (54, true, 4), (55, true, 1), (56, true, 2), (57, true, 2), (58, true, 2), (60, true, 4), (61, true, 4), (63, true, 4), (65, true, 4), (67, true, 4), (68, true, 4), (69, true, 10), (70, true, 2), (71, false, 2), (72, true, 6), (73, false, 36)])
    (bcert := [(1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1257, false, 4), (1260, false, 4), (1262, false, 4), (1268, false, 4), (1269, false, 4), (1272, false, 4), (1273, false, 4), (1284, false, 4), (1286, false, 4), (1292, false, 4), (1294, false, 4), (1316, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R127J21t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
