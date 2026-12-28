import ProofLab.Erdos1011N41S8L7R191J149T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R191J149t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 191 149 2 ++ [⟨[(118, (1 : Int))], none, some (0 : Int)⟩, ⟨[(133, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 191 149 2 ++ [⟨[(118, (1 : Int))], none, some (0 : Int)⟩, ⟨[(133, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R191J149t2_sparse2)
    (cert := [(0, true, 20), (1, true, 14), (3, true, 20), (5, true, 5), (6, true, 4), (7, true, 14), (8, true, 14), (9, true, 9), (10, true, 1), (11, true, 9), (12, true, 28), (14, true, 4), (15, true, 2), (16, true, 10), (17, true, 10), (18, true, 5), (19, true, 5), (20, true, 5), (22, true, 10), (23, true, 5), (24, true, 6), (25, true, 5), (26, true, 5), (27, true, 6), (29, true, 11), (30, true, 3), (31, true, 3), (34, true, 5), (35, true, 5), (36, true, 5), (37, true, 15), (38, true, 15), (39, true, 15), (40, true, 20), (41, true, 9), (42, true, 6), (43, true, 5), (46, true, 9), (47, false, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R191J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R191J149t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 191 149 2 ++ [⟨[(118, (1 : Int))], none, some (0 : Int)⟩, ⟨[(133, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 191 149 2 ++ [⟨[(118, (1 : Int))], none, some (0 : Int)⟩, ⟨[(133, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R191J149t2_sparse2)
    (cert := [(0, true, 16), (2, true, 2), (3, true, 20), (4, true, 14), (5, true, 6), (7, true, 16), (8, true, 16), (9, true, 14), (11, true, 16), (13, true, 20), (16, true, 14), (17, true, 14), (18, true, 8), (19, true, 6), (20, true, 6), (21, true, 2), (22, true, 14), (24, true, 8), (27, true, 6), (28, true, 6), (30, true, 4), (31, true, 4), (32, true, 2), (33, true, 2), (34, true, 14), (36, true, 7), (37, true, 12), (38, true, 16), (39, true, 22), (40, true, 20), (41, true, 14), (44, true, 2), (45, true, 6), (46, true, 16), (47, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R191J149t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
