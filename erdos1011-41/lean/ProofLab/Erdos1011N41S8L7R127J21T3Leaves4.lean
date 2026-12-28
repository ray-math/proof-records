import ProofLab.Erdos1011N41S8L7R127J21T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 3 ++ [⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 3 ++ [⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R127J21t3_sparse4)
    (cert := [(0, true, 46), (2, true, 28), (3, true, 30), (4, true, 48), (5, true, 10), (6, true, 24), (7, true, 50), (9, true, 48), (10, true, 46), (11, true, 10), (13, true, 38), (14, true, 6), (15, true, 4), (17, true, 34), (18, true, 42), (19, true, 6), (20, true, 42), (21, true, 26), (22, true, 10), (23, true, 26), (24, true, 2), (25, true, 6), (26, true, 8), (27, true, 10), (28, true, 2), (29, true, 10), (30, true, 20), (31, true, 28), (32, true, 26), (33, true, 14), (35, true, 4), (37, true, 14), (38, true, 2), (40, true, 8), (41, true, 6), (42, true, 26), (43, true, 14), (46, true, 14), (47, true, 14), (49, true, 6), (50, true, 7), (51, true, 10), (52, true, 2), (53, true, 4), (54, true, 38), (55, true, 4), (56, true, 2), (57, true, 2), (58, true, 4), (59, true, 2), (60, true, 6), (61, true, 2), (62, true, 2), (63, true, 4), (66, true, 2), (67, true, 4), (68, true, 34), (69, true, 38), (70, true, 42), (72, true, 42)])
    (bcert := [(1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1262, false, 4), (1268, false, 4), (1272, false, 4), (1284, false, 4), (1285, false, 2), (1286, false, 4), (1292, false, 4), (1294, false, 4), (1316, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R127J21t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 3 ++ [⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 3 ++ [⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R127J21t3_sparse4)
    (cert := [(0, true, 542), (1, true, 378), (2, true, 264), (4, true, 122), (6, true, 236), (7, true, 438), (8, true, 54), (9, true, 600), (10, true, 490), (12, true, 108), (13, true, 378), (14, true, 58), (16, true, 478), (17, true, 382), (19, true, 10), (20, true, 434), (21, true, 270), (22, true, 108), (23, true, 270), (25, true, 104), (26, true, 58), (27, true, 108), (28, true, 66), (29, true, 108), (30, true, 216), (31, true, 270), (32, true, 270), (34, true, 162), (35, true, 56), (36, true, 162), (39, true, 104), (41, true, 58), (42, true, 270), (44, true, 162), (45, true, 162), (48, true, 162), (49, true, 66), (50, true, 81), (51, true, 108), (53, true, 488), (54, true, 378), (55, true, 56), (57, true, 66), (58, true, 56), (60, true, 66), (61, true, 10), (62, true, 54), (64, true, 44), (65, true, 56), (66, true, 2), (67, true, 56), (68, true, 382), (69, true, 378), (70, true, 434), (71, true, 478)])
    (bcert := [(1252, false, 56), (1253, false, 56), (1254, false, 56), (1256, false, 56), (1260, false, 56), (1261, false, 2), (1262, false, 56), (1268, false, 56), (1272, false, 56), (1284, false, 56), (1285, false, 2), (1286, false, 56), (1292, false, 56), (1293, false, 2), (1294, false, 56), (1316, false, 56)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R127J21t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
