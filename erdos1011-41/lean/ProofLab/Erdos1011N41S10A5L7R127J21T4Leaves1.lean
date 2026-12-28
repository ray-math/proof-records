import ProofLab.Erdos1011N41S10A5L7R127J21T4Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R127J21t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 4 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 127 21 4 ++ [⟨[(568, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R127J21t4_sparse1)
    (cert := [(0, true, 138), (1, true, 138), (2, true, 138), (3, true, 138), (4, true, 138), (5, true, 138), (6, true, 138), (7, true, 6), (8, true, 72), (9, true, 72), (10, true, 115), (11, true, 6), (12, true, 66), (13, true, 72), (14, true, 138), (15, true, 138), (16, true, 138), (17, true, 138), (18, true, 66), (19, true, 138), (20, true, 138), (21, true, 72), (22, true, 54), (23, true, 18), (24, true, 69), (25, true, 23), (26, true, 23), (27, true, 72), (28, true, 72), (29, true, 54), (30, true, 18), (31, true, 72), (32, true, 115), (33, true, 72), (34, true, 72), (35, true, 66), (36, true, 12), (37, true, 138), (38, true, 115), (39, true, 84), (40, true, 66), (41, true, 66), (42, true, 69), (43, true, 23), (44, true, 23), (45, true, 115), (46, true, 60), (47, true, 138), (48, true, 18), (49, true, 138), (50, true, 30), (51, true, 48), (52, true, 43), (53, true, 29), (54, true, 138), (55, true, 138), (56, true, 894)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R127J21t4_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
