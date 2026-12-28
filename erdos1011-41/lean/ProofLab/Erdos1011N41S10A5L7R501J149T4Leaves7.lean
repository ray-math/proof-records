import ProofLab.Erdos1011N41S10A5L7R501J149T4Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t4_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(696, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t4_sparse7)
    (cert := [(30, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (63, false, 1), (64, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t4_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R501J149t4_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 501 149 4 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R501J149t4_sparse7)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 12), (3, true, 2), (4, true, 2), (5, true, 1), (6, true, 12), (7, true, 4), (8, true, 10), (9, true, 2), (10, true, 12), (11, true, 2), (12, true, 10), (13, true, 12), (14, true, 10), (15, true, 8), (16, true, 6), (17, true, 6), (18, true, 7), (19, true, 3), (20, true, 10), (21, true, 6), (22, true, 96), (23, true, 20), (24, true, 6), (25, true, 6), (26, true, 10), (27, true, 4), (28, true, 12), (29, true, 6), (31, true, 12), (32, true, 6), (33, true, 2), (34, true, 6), (35, true, 6), (36, true, 12), (40, true, 20), (41, true, 12), (42, true, 8), (43, true, 4), (44, true, 12), (45, true, 4), (46, true, 20), (47, true, 12), (48, true, 8), (49, true, 12), (50, true, 8), (51, true, 40), (52, true, 6), (53, true, 6), (54, true, 6), (55, true, 8), (56, true, 12), (57, true, 6), (58, true, 4), (59, true, 9), (60, true, 12), (61, true, 2), (63, true, 12), (64, false, 96)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R501J149t4_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
