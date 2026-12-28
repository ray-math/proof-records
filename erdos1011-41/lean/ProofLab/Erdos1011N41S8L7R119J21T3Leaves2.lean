import ProofLab.Erdos1011N41S8L7R119J21T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R119J21t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R119J21t3_sparse2)
    (cert := [(0, true, 7), (1, true, 3), (2, true, 8), (3, true, 2), (4, true, 4), (5, true, 4), (6, true, 2), (7, true, 8), (8, true, 4), (9, true, 8), (10, true, 9), (11, true, 6), (12, true, 2), (13, true, 1), (16, true, 6), (17, true, 7), (18, true, 7), (19, true, 9), (20, true, 6), (21, true, 22), (24, true, 7), (26, true, 6), (28, true, 13), (29, true, 2), (32, true, 1), (35, true, 6), (37, true, 6), (38, true, 6), (39, true, 1), (40, true, 3), (41, true, 6), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 1), (52, true, 1), (53, true, 2), (54, true, 6), (55, false, 22), (56, true, 17)])
    (bcert := [(1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1268, false, 1), (1284, false, 1), (1285, false, 1), (1286, false, 1), (1316, false, 1), (1332, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R119J21t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R119J21t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R119J21t3_sparse2)
    (cert := [(0, true, 4), (1, true, 2), (2, true, 4), (4, true, 2), (5, true, 2), (7, true, 2), (9, true, 4), (10, true, 4), (11, true, 2), (14, true, 14), (15, true, 2), (17, true, 2), (18, true, 2), (20, true, 2), (22, true, 4), (23, true, 2), (25, true, 2), (27, true, 4), (29, true, 2), (30, true, 2), (31, true, 2), (33, true, 2), (34, true, 2), (36, true, 2), (37, true, 4), (38, true, 2), (40, true, 1), (41, true, 2), (42, true, 2), (53, true, 2), (54, true, 4), (55, true, 4), (56, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R119J21t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
