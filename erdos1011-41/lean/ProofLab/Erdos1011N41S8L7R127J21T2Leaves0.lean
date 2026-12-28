import ProofLab.Erdos1011N41S8L7R127J21T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R127J21t2_sparse0)
    (cert := [(0, true, 26), (1, true, 12), (2, true, 36), (4, true, 4), (5, true, 34), (6, true, 20), (8, true, 34), (9, true, 20), (10, true, 6), (11, true, 6), (13, true, 2), (15, true, 66), (16, true, 16), (17, true, 48), (19, true, 6), (20, true, 6), (21, true, 6), (22, true, 2), (24, true, 6), (25, true, 6), (27, true, 2), (28, true, 4), (29, true, 12), (31, true, 6), (33, true, 6), (35, true, 8), (37, true, 6), (39, true, 2), (41, true, 6), (42, true, 6), (43, true, 6), (44, true, 6), (45, true, 6), (47, true, 6), (48, true, 3), (50, true, 16), (51, true, 16), (52, true, 2), (55, true, 2), (56, true, 2), (58, true, 2), (59, true, 14), (60, true, 14), (61, true, 2), (62, true, 2), (64, true, 2), (65, false, 66), (66, false, 48)])
    (bcert := [(1252, false, 16), (1253, false, 16), (1254, false, 16), (1256, false, 16), (1257, false, 14), (1260, false, 16), (1262, false, 16), (1268, false, 16), (1270, false, 2), (1272, false, 2), (1284, false, 16), (1286, false, 14), (1292, false, 14), (1294, false, 14), (1316, false, 16), (1318, false, 16), (1324, false, 16), (1326, false, 16), (1332, false, 14)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R127J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R127J21t2_sparse0)
    (cert := [(0, true, 24), (2, true, 38), (3, true, 38), (6, true, 19), (7, true, 14), (8, true, 38), (9, true, 33), (10, true, 6), (12, true, 92), (14, true, 14), (15, true, 22), (16, true, 5), (18, true, 12), (19, true, 6), (21, true, 6), (23, true, 6), (26, true, 3), (30, true, 6), (31, true, 6), (32, true, 2), (33, true, 4), (34, true, 12), (36, true, 14), (37, true, 2), (38, true, 4), (40, true, 6), (42, true, 6), (43, true, 6), (44, true, 6), (45, true, 6), (46, true, 5), (49, true, 3), (50, true, 5), (51, true, 12), (53, true, 3), (54, true, 12), (55, true, 14), (57, true, 5), (58, true, 2), (59, true, 3), (60, true, 10), (61, true, 9), (63, true, 12), (64, true, 2), (65, false, 22), (66, true, 12), (67, false, 92)])
    (bcert := [(1252, false, 12), (1253, false, 12), (1254, false, 12), (1256, false, 12), (1257, false, 10), (1260, false, 12), (1262, false, 12), (1268, false, 12), (1272, false, 2), (1284, false, 12), (1286, false, 12), (1292, false, 12), (1294, false, 12), (1316, false, 12), (1332, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R127J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
