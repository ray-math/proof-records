import ProofLab.Erdos1011N41S8L7R119J21T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R119J21t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R119J21t3_sparse4)
    (cert := [(0, true, 18), (2, true, 13), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 14), (7, true, 6), (9, true, 13), (10, true, 14), (11, true, 1), (12, true, 1), (13, true, 32), (15, true, 6), (16, true, 4), (17, true, 10), (18, true, 1), (19, true, 10), (21, true, 3), (23, true, 8), (25, true, 2), (26, true, 6), (27, true, 3), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 6), (32, true, 4), (34, true, 3), (35, true, 6), (37, true, 4), (38, true, 1), (40, true, 6), (41, true, 2), (42, true, 4), (44, true, 4), (45, true, 4), (46, true, 4), (47, true, 4), (49, true, 4), (50, true, 4), (51, true, 4), (52, true, 4), (54, true, 5), (55, true, 5), (56, true, 8), (57, true, 10), (58, false, 32), (59, true, 5), (60, true, 10)])
    (bcert := [(1132, false, 4), (1133, false, 4), (1134, false, 4), (1164, false, 4), (1166, false, 4), (1196, false, 4), (1198, false, 4), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1257, false, 4), (1260, false, 4), (1268, false, 4), (1284, false, 4), (1286, false, 4), (1316, false, 4), (1332, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R119J21t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R119J21t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R119J21t3_sparse4)
    (cert := [(0, true, 126), (1, true, 36), (2, true, 86), (5, true, 54), (7, true, 90), (8, true, 54), (9, true, 122), (10, true, 90), (11, true, 4), (12, true, 4), (14, true, 90), (15, true, 4), (17, true, 54), (18, true, 4), (20, true, 36), (21, true, 34), (22, true, 24), (23, true, 90), (24, true, 54), (26, true, 90), (27, true, 58), (28, true, 18), (29, true, 18), (30, true, 8), (31, true, 90), (33, true, 50), (34, true, 8), (36, true, 8), (38, true, 4), (39, true, 23), (40, true, 90), (41, true, 54), (42, true, 36), (43, true, 36), (44, true, 36), (48, true, 36), (51, true, 36), (53, true, 36), (54, true, 86), (55, true, 86), (56, true, 90), (57, true, 54), (58, true, 90)])
    (bcert := [(1252, false, 36), (1253, false, 36), (1254, false, 36), (1256, false, 36), (1257, false, 36), (1268, false, 36), (1269, false, 36), (1272, false, 36), (1273, false, 36), (1284, false, 36), (1286, false, 36), (1316, false, 36), (1318, false, 36)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R119J21t3_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
