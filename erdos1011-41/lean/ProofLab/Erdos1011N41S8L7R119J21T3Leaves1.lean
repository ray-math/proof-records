import ProofLab.Erdos1011N41S8L7R119J21T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R119J21t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(166, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R119J21t3_sparse1)
    (cert := [(0, true, 82), (1, true, 12), (3, true, 27), (7, true, 55), (8, true, 12), (9, true, 62), (10, true, 39), (11, true, 20), (12, true, 16), (15, true, 16), (16, true, 4), (17, true, 55), (18, true, 16), (20, true, 16), (23, true, 4), (24, true, 18), (25, true, 30), (28, true, 12), (29, true, 4), (31, true, 12), (32, true, 12), (33, true, 8), (34, true, 82), (35, true, 48), (37, true, 4), (38, true, 27), (39, true, 5), (40, true, 186), (42, true, 43), (45, true, 48), (46, true, 32), (47, true, 16), (48, true, 16), (49, true, 43), (50, true, 16), (52, true, 55), (53, true, 12), (54, true, 4), (55, true, 12), (56, true, 27), (59, true, 27), (60, true, 27), (61, true, 27), (63, true, 27), (64, true, 27), (65, true, 66), (66, false, 202), (67, true, 55)])
    (bcert := [(1252, false, 27), (1253, false, 27), (1254, false, 27), (1256, false, 27), (1257, false, 27), (1268, false, 27), (1284, false, 27), (1285, false, 27), (1286, false, 27), (1288, false, 27), (1289, false, 27), (1316, false, 27), (1318, false, 27)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R119J21t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R119J21t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 3 ++ [⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R119J21t3_sparse1)
    (cert := [(0, true, 7), (1, true, 3), (2, true, 1), (3, true, 7), (4, true, 3), (5, true, 3), (6, true, 1), (7, true, 3), (9, true, 7), (10, true, 5), (11, true, 3), (13, true, 4), (14, true, 2), (19, true, 2), (21, true, 3), (22, true, 3), (24, true, 5), (25, true, 1), (26, true, 21), (27, true, 6), (30, true, 6), (33, true, 12), (35, true, 1), (36, true, 5), (37, true, 2), (41, true, 5), (43, true, 3), (44, true, 3), (51, true, 3), (53, true, 3), (56, true, 2), (57, true, 2), (58, true, 2), (61, true, 2), (62, true, 2), (63, true, 2), (66, true, 5), (67, false, 21), (68, false, 8)])
    (bcert := [(1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1257, false, 2), (1268, false, 2), (1284, false, 2), (1286, false, 2), (1316, false, 2), (1318, false, 2), (1332, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R119J21t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
