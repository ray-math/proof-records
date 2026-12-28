import ProofLab.Erdos1011N41S8L7R127J21T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R127J21t2_sparse6)
    (cert := [(0, true, 1), (1, true, 1), (5, true, 1), (6, true, 1), (8, true, 1), (10, true, 1), (13, true, 5), (18, true, 1), (24, true, 1), (26, true, 1), (27, true, 1), (32, true, 1), (34, true, 1), (40, true, 1), (42, true, 1), (52, true, 1), (55, false, 1), (56, true, 1), (57, false, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R127J21t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R127J21t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 127 21 2 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(168, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R127J21t2_sparse6)
    (cert := [(0, true, 45), (2, true, 38), (3, true, 38), (4, true, 6), (5, true, 71), (6, true, 74), (7, true, 38), (8, true, 127), (9, true, 29), (10, true, 42), (11, true, 35), (12, true, 6), (14, true, 35), (15, true, 6), (16, true, 6), (17, true, 4), (19, true, 6), (20, true, 3), (21, true, 6), (22, true, 6), (23, true, 4), (25, true, 6), (26, true, 33), (28, true, 33), (29, true, 6), (30, true, 2), (31, true, 2), (33, true, 6), (34, true, 39), (35, true, 6), (36, true, 6), (37, true, 6), (38, true, 3), (39, true, 3), (40, true, 42), (41, true, 6), (42, true, 4), (43, true, 29), (44, true, 3), (45, true, 29), (46, true, 29), (47, true, 3), (48, true, 3), (49, true, 29), (50, true, 3), (51, true, 29), (52, true, 42), (53, true, 35), (54, true, 6), (55, false, 127), (56, true, 33), (57, true, 35)])
    (bcert := [(1252, false, 29), (1253, false, 29), (1254, false, 29), (1256, false, 29), (1257, false, 29), (1260, false, 29), (1262, false, 29), (1268, false, 29), (1269, false, 26), (1272, false, 26), (1273, false, 26), (1284, false, 29), (1286, false, 29), (1292, false, 29), (1294, false, 29), (1316, false, 29), (1320, false, 23), (1332, false, 26), (1336, false, 23)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R127J21t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
