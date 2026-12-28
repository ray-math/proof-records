import ProofLab.Erdos1011N41S8L7R245J21T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l7_R245J21t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 245 21 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 39 13 0 245 21 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(136, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l7_R245J21t2_sparse2)
    (cert := [(0, true, 6), (1, true, 2), (2, true, 2), (3, true, 4), (4, true, 2), (5, true, 4), (6, true, 2), (7, true, 6), (8, true, 4), (9, true, 6), (10, true, 4), (11, true, 4), (12, true, 6), (13, true, 6), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 6), (18, true, 4), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 2), (24, true, 5), (25, true, 4), (26, true, 2), (27, true, 4), (28, true, 4), (29, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l7_R245J21t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
