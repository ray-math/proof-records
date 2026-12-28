import ProofLab.Erdos1011N41S8L7R119J21T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R119J21t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 4 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 4 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R119J21t4_sparse0)
    (cert := [(0, true, 6), (1, true, 6), (4, true, 6), (5, true, 6), (7, true, 6), (9, true, 6), (13, true, 16), (14, true, 6), (20, true, 4), (21, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (34, true, 2), (35, true, 4), (37, true, 26), (38, true, 2), (39, true, 4), (42, true, 8), (43, true, 2), (44, true, 4), (45, true, 6), (46, true, 4), (48, true, 3), (49, true, 6), (51, true, 2), (52, true, 4), (54, false, 16), (55, false, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R119J21t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R119J21t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 4 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 4 ++ [⟨[(166, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R119J21t4_sparse0)
    (cert := [(2, true, 12), (3, true, 20), (4, true, 8), (6, true, 8), (8, true, 28), (9, true, 38), (10, true, 28), (11, true, 20), (12, true, 10), (15, true, 258), (16, true, 58), (17, true, 20), (18, true, 46), (19, true, 28), (20, true, 20), (22, true, 58), (23, true, 10), (24, true, 20), (25, true, 28), (26, true, 116), (29, true, 8), (30, true, 8), (31, true, 4), (32, true, 4), (33, true, 28), (34, true, 10), (35, true, 20), (36, true, 8), (40, true, 20), (41, true, 10), (42, true, 28), (47, true, 29), (50, true, 20), (53, true, 8), (56, false, 258)])
    (bcert := [(238, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R119J21t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
