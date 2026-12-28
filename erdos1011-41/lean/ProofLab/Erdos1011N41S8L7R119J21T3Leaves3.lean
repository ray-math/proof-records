import ProofLab.Erdos1011N41S8L7R119J21T3Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R119J21t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R119J21t3_sparse3)
    (cert := [(0, true, 13), (1, true, 29), (2, true, 18), (5, true, 22), (6, true, 13), (8, true, 20), (9, true, 18), (10, true, 4), (11, true, 2), (13, true, 9), (15, true, 2), (16, true, 105), (17, true, 28), (19, true, 13), (20, true, 22), (21, true, 2), (25, true, 3), (26, true, 3), (27, true, 13), (30, true, 4), (31, true, 18), (32, true, 6), (34, true, 4), (36, true, 13), (38, true, 28), (40, true, 26), (41, true, 13), (43, true, 2), (45, true, 13), (47, true, 4), (48, true, 9), (50, true, 9), (52, true, 18), (53, true, 18), (54, true, 9), (56, true, 9), (58, true, 9), (61, true, 9), (62, true, 9), (64, true, 16), (66, true, 13), (67, true, 22), (68, false, 105), (69, false, 30)])
    (bcert := [(292, false, 2), (1252, false, 9), (1253, false, 9), (1254, false, 9), (1256, false, 9), (1257, false, 9), (1268, false, 9), (1284, false, 9), (1285, false, 9), (1286, false, 9), (1316, false, 9), (1332, false, 9)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R119J21t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R119J21t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R119J21t3_sparse3)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 4), (3, true, 14), (4, true, 2), (5, true, 18), (6, true, 12), (7, true, 10), (8, true, 18), (9, true, 12), (12, true, 2), (14, true, 2), (16, true, 32), (18, true, 4), (19, true, 8), (20, true, 4), (22, true, 42), (23, true, 2), (24, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 4), (31, true, 14), (32, true, 2), (33, true, 2), (35, true, 6), (37, true, 6), (39, true, 2), (41, true, 4), (42, true, 6), (44, true, 1), (45, true, 8), (46, true, 2), (48, true, 6), (49, true, 2), (51, true, 6), (54, true, 4), (55, true, 6), (56, true, 4), (57, true, 6), (58, true, 6), (59, true, 2), (60, true, 2), (63, true, 2), (64, true, 14), (65, true, 6), (66, true, 2), (67, true, 4), (68, false, 32), (69, true, 4), (70, false, 42)])
    (bcert := [(1132, false, 2), (1133, false, 2), (1134, false, 2), (1164, false, 2), (1166, false, 2), (1196, false, 2), (1198, false, 2), (1252, false, 6), (1253, false, 6), (1254, false, 6), (1256, false, 6), (1257, false, 6), (1260, false, 2), (1262, false, 2), (1268, false, 6), (1270, false, 2), (1284, false, 6), (1285, false, 2), (1286, false, 6), (1292, false, 2), (1294, false, 2), (1316, false, 6), (1318, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R119J21t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
