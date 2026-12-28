import ProofLab.Erdos1011N41S8L7R247J149T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R247J149t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 247 149 4 ++ [⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(133, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 247 149 4 ++ [⟨[(136, (1 : Int))], some (1 : Int), none⟩, ⟨[(133, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R247J149t4_sparse1)
    (cert := [(0, true, 34), (1, true, 12), (2, true, 10), (3, true, 4), (5, true, 24), (6, true, 4), (7, true, 34), (8, true, 24), (9, true, 6), (10, true, 30), (12, true, 30), (13, true, 30), (15, true, 30), (16, true, 30), (17, true, 30), (19, true, 6), (21, true, 10), (24, true, 30), (25, true, 6), (26, true, 6), (28, true, 6), (31, true, 6), (32, true, 10), (33, true, 10), (35, true, 8), (36, true, 2), (37, true, 10), (38, true, 15), (39, true, 12), (40, true, 34), (41, true, 40), (42, true, 30), (43, true, 24), (45, true, 10), (47, true, 6), (49, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R247J149t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R247J149t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 247 149 4 ++ [⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(118, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 247 149 4 ++ [⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(118, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R247J149t4_sparse1)
    (cert := [(0, true, 6), (2, true, 4), (4, true, 10), (5, true, 4), (6, true, 2), (7, true, 10), (9, true, 6), (10, true, 10), (11, true, 2), (13, true, 10), (14, true, 4), (15, true, 10), (16, true, 8), (17, true, 10), (18, true, 30), (20, true, 2), (22, true, 6), (23, true, 10), (25, true, 6), (27, true, 4), (29, true, 4), (30, true, 6), (32, true, 6), (33, true, 4), (34, true, 4), (35, true, 8), (37, true, 6), (38, true, 5), (39, true, 10), (40, true, 16), (41, true, 16), (42, true, 10), (43, true, 4), (44, true, 4), (45, true, 6), (46, true, 2), (49, false, 2), (50, false, 30)])
    (bcert := [(172, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R247J149t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
