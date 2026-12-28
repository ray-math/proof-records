import ProofLab.Erdos1011N41S8L7R119J21T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R119J21t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 4 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 4 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R119J21t4_sparse1)
    (cert := [(0, true, 33), (1, true, 3), (2, true, 27), (3, true, 15), (4, true, 21), (5, true, 15), (7, true, 33), (8, true, 6), (9, true, 27), (10, true, 27), (11, true, 13), (13, true, 27), (15, true, 6), (18, true, 6), (19, true, 27), (21, true, 94), (23, true, 27), (24, true, 27), (25, true, 27), (26, true, 13), (27, true, 27), (28, true, 6), (29, true, 27), (30, true, 67), (33, true, 6), (34, true, 6), (35, true, 6), (37, true, 13), (38, true, 27), (40, true, 6), (42, true, 33), (44, true, 33), (45, true, 7), (47, true, 6), (50, true, 7), (51, true, 13), (53, true, 6), (54, true, 27), (57, true, 6), (59, true, 33), (60, true, 27), (61, false, 94)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R119J21t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R119J21t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 4 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 4 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R119J21t4_sparse1)
    (cert := [(0, true, 80), (2, true, 77), (4, true, 40), (6, true, 80), (7, true, 64), (9, true, 77), (10, true, 56), (12, true, 3), (14, true, 3), (16, true, 182), (17, true, 3), (18, true, 24), (19, true, 56), (20, true, 3), (22, true, 56), (24, true, 24), (25, true, 37), (26, true, 6), (28, true, 40), (31, true, 40), (32, true, 3), (33, true, 24), (34, true, 24), (35, true, 8), (36, true, 16), (37, true, 12), (38, true, 31), (39, true, 16), (40, true, 8), (41, true, 6), (42, true, 64), (43, true, 16), (44, true, 37), (45, true, 22), (46, true, 22), (48, true, 40), (49, true, 3), (52, true, 17), (53, true, 64), (54, true, 40), (55, true, 24), (56, true, 16), (58, false, 182), (59, true, 61), (60, true, 56), (61, true, 56)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R119J21t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
