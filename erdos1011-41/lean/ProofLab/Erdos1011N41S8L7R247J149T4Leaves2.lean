import ProofLab.Erdos1011N41S8L7R247J149T4Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R247J149t4_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 247 149 4 ++ [⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(118, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 247 149 4 ++ [⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(118, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R247J149t4_sparse2)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 4), (4, true, 4), (6, true, 4), (8, true, 6), (9, true, 8), (10, true, 10), (11, true, 6), (12, true, 2), (13, true, 10), (16, true, 10), (18, true, 2), (20, true, 10), (21, true, 10), (22, true, 10), (24, true, 8), (25, true, 2), (26, true, 10), (29, true, 2), (30, true, 2), (31, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 5), (39, true, 2), (40, true, 12), (41, true, 12), (42, true, 10), (43, true, 8), (44, true, 2), (45, true, 2), (48, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R247J149t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R247J149t4_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 247 149 4 ++ [⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(118, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 247 149 4 ++ [⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(118, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R247J149t4_sparse2)
    (cert := [(0, true, 20), (3, true, 4), (4, true, 4), (5, true, 4), (7, true, 12), (8, true, 6), (10, true, 12), (11, true, 12), (12, true, 2), (13, true, 14), (14, true, 12), (15, true, 12), (16, true, 12), (17, true, 8), (19, true, 2), (20, true, 12), (21, true, 14), (22, true, 8), (23, true, 6), (27, true, 14), (28, true, 8), (30, true, 8), (31, true, 8), (32, true, 4), (33, true, 4), (38, true, 7), (39, true, 12), (40, true, 20), (41, true, 20), (42, true, 20), (43, true, 12), (44, true, 8), (46, true, 12), (47, true, 12)])
    (bcert := [(140, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R247J149t4_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
