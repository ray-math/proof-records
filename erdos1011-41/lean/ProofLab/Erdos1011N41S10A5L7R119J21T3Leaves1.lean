import ProofLab.Erdos1011N41S10A5L7R119J21T3Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R119J21t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 119 21 3 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R119J21t3_sparse1)
    (cert := [(0, true, 21), (1, true, 21), (2, true, 21), (3, true, 21), (4, true, 21), (5, true, 21), (6, true, 21), (7, true, 21), (8, true, 91), (9, true, 18), (10, true, 6), (11, true, 21), (12, true, 21), (13, true, 21), (14, true, 3), (15, true, 12), (16, true, 12), (17, true, 21), (18, true, 3), (19, true, 21), (20, true, 3), (21, true, 21), (22, true, 21), (23, true, 21), (24, true, 7), (25, true, 21), (26, true, 21), (27, true, 15), (28, true, 9), (29, true, 6), (30, true, 18), (31, true, 21), (32, true, 7), (33, true, 21), (34, true, 21), (35, true, 21), (36, true, 21), (37, true, 21), (38, true, 14), (39, true, 14), (40, true, 21), (41, true, 21), (42, true, 21), (43, true, 24), (44, true, 32), (45, true, 21), (46, true, 21), (47, true, 21)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R119J21t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
