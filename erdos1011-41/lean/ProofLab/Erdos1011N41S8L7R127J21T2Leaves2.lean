import ProofLab.Erdos1011N41S8L7R127J21T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R127J21t2_sparse2)
    (cert := [(0, true, 14), (4, true, 5), (5, true, 7), (6, true, 6), (7, true, 14), (9, true, 6), (10, true, 13), (11, true, 6), (12, true, 6), (15, true, 1), (16, true, 14), (19, true, 6), (21, true, 6), (22, true, 6), (23, true, 1), (24, true, 5), (25, true, 1), (31, true, 6), (32, true, 55), (34, true, 8), (35, true, 6), (36, true, 8), (38, true, 8), (39, true, 6), (40, true, 8), (41, true, 6), (42, true, 6), (43, true, 3), (44, true, 3), (46, true, 6), (47, true, 1), (48, true, 5), (52, true, 3), (54, true, 14), (55, true, 6), (56, true, 1), (57, true, 7), (65, true, 14), (67, false, 61)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R127J21t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R127J21t2_sparse2)
    (cert := [(0, true, 7), (1, true, 3), (2, true, 2), (3, true, 3), (5, true, 4), (6, true, 1), (8, true, 3), (9, true, 3), (10, true, 7), (11, true, 4), (13, true, 3), (14, true, 6), (16, true, 6), (17, true, 10), (18, true, 29), (19, true, 3), (20, true, 6), (21, true, 3), (26, true, 6), (27, true, 1), (28, true, 3), (29, true, 3), (30, true, 12), (33, true, 6), (37, true, 3), (42, true, 3), (45, true, 2), (49, true, 1), (50, true, 1), (51, true, 5), (53, true, 3), (54, true, 6), (55, true, 3), (58, true, 1), (59, true, 1), (60, true, 1), (61, true, 1), (62, true, 1), (63, true, 1), (64, true, 1), (65, true, 6), (66, false, 10), (67, true, 3), (68, false, 29)])
    (bcert := [(1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1257, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1284, false, 1), (1286, false, 1), (1292, false, 1), (1294, false, 1), (1316, false, 1), (1318, false, 1), (1324, false, 1), (1326, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R127J21t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
