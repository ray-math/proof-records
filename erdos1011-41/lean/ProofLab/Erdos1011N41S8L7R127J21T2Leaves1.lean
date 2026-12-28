import ProofLab.Erdos1011N41S8L7R127J21T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R127J21t2_sparse1)
    (cert := [(0, true, 22), (1, true, 2), (2, true, 24), (3, true, 6), (4, true, 2), (5, true, 22), (7, true, 22), (8, true, 8), (9, true, 22), (10, true, 2), (11, true, 8), (12, true, 10), (13, true, 2), (15, true, 38), (16, true, 4), (17, true, 10), (18, true, 6), (19, true, 10), (20, true, 6), (21, true, 2), (23, true, 68), (25, true, 14), (26, true, 4), (27, true, 10), (29, true, 24), (30, true, 6), (31, true, 2), (34, true, 6), (37, true, 2), (38, true, 2), (40, true, 6), (41, true, 2), (43, true, 2), (45, true, 2), (46, true, 4), (48, true, 6), (49, true, 1), (51, true, 4), (52, true, 6), (53, true, 2), (54, true, 8), (55, true, 4), (56, true, 4), (57, true, 4), (61, true, 4), (64, true, 4), (65, true, 8), (66, true, 8), (69, true, 4), (71, false, 38), (72, true, 10), (73, true, 2), (74, false, 68)])
    (bcert := [(1252, false, 8), (1253, false, 8), (1254, false, 8), (1256, false, 8), (1257, false, 4), (1260, false, 8), (1261, false, 4), (1262, false, 8), (1268, false, 8), (1284, false, 8), (1285, false, 4), (1286, false, 8), (1292, false, 8), (1293, false, 4), (1294, false, 8), (1316, false, 8), (1332, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R127J21t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R127J21t2_sparse1)
    (cert := [(0, true, 61), (2, true, 63), (3, true, 2), (5, true, 62), (6, true, 5), (7, true, 62), (9, true, 60), (11, true, 10), (14, true, 1), (15, true, 90), (16, true, 3), (17, true, 20), (18, true, 10), (20, true, 10), (21, true, 7), (22, true, 3), (24, true, 20), (28, true, 10), (30, true, 10), (32, true, 10), (33, true, 1), (35, true, 1), (36, true, 10), (38, true, 6), (39, true, 4), (40, true, 10), (41, true, 10), (42, true, 3), (44, true, 10), (45, true, 10), (46, true, 3), (47, true, 3), (50, true, 5), (52, true, 3), (54, true, 20), (58, true, 1), (59, true, 1), (60, true, 3), (61, true, 3), (62, true, 3), (63, true, 3), (65, true, 18), (66, true, 20), (67, true, 20), (68, true, 1), (70, true, 1), (71, false, 90), (72, true, 20), (74, true, 20)])
    (bcert := [(1252, false, 20), (1253, false, 20), (1254, false, 20), (1256, false, 20), (1257, false, 20), (1260, false, 20), (1262, false, 20), (1268, false, 20), (1284, false, 20), (1286, false, 20), (1292, false, 20), (1294, false, 20), (1316, false, 20), (1332, false, 17)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R127J21t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
