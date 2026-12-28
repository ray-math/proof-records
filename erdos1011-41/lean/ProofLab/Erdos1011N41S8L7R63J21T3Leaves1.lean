import ProofLab.Erdos1011N41S8L7R63J21T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R63J21t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 63 21 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 63 21 3 ++ [⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R63J21t3_sparse1)
    (cert := [(0, true, 25), (1, true, 16), (2, true, 16), (3, true, 25), (4, true, 11), (5, true, 25), (6, true, 16), (7, true, 8), (8, true, 8), (9, true, 16), (10, true, 8), (11, true, 16), (12, true, 8), (13, true, 9), (14, true, 16), (15, true, 8), (16, true, 9), (17, true, 1), (18, true, 8), (19, true, 5), (20, true, 4), (21, true, 7), (22, true, 2), (23, true, 1), (24, true, 17), (25, true, 6), (26, true, 8), (27, true, 8), (28, true, 8), (29, true, 16), (30, true, 5), (31, true, 11), (32, true, 8), (33, true, 25), (34, true, 16), (35, true, 9), (36, true, 16), (37, true, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R63J21t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
