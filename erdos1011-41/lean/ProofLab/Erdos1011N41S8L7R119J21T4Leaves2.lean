import ProofLab.Erdos1011N41S8L7R119J21T4Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R119J21t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 4 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 4 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R119J21t4_sparse2)
    (cert := [(0, true, 3), (2, true, 2), (4, true, 1), (5, true, 1), (6, true, 1), (7, true, 2), (8, true, 4), (11, true, 3), (12, true, 3), (13, true, 14), (16, true, 1), (18, true, 2), (19, true, 3), (20, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 1), (29, true, 1), (30, true, 1), (33, true, 1), (34, true, 2), (35, true, 3), (36, true, 9), (38, true, 6), (39, true, 3), (41, true, 3), (42, true, 2), (43, true, 1), (44, true, 3), (45, false, 17)])
    (bcert := [(110, false, 3), (230, false, 3), (238, false, 2), (260, false, 1), (268, false, 9), (270, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R119J21t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R119J21t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 4 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 119 21 4 ++ [⟨[(166, (1 : Int))], none, some (0 : Int)⟩, ⟨[(172, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R119J21t4_sparse2)
    (cert := [(0, true, 1), (1, true, 1), (3, true, 1), (6, true, 1), (7, true, 1), (8, true, 1), (9, true, 1), (10, true, 1), (12, true, 1), (14, true, 8), (15, true, 2), (16, true, 1), (17, true, 1), (19, true, 1), (20, true, 1), (21, true, 2), (22, true, 1), (23, true, 1), (24, true, 4), (31, true, 1), (32, true, 1), (36, true, 1), (37, true, 1), (40, true, 1), (42, true, 1), (44, true, 1), (46, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R119J21t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
